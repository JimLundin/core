import Reference.Rules
import Reference.Confluence

namespace Core

def Raw.Closed (s : Raw) : Prop :=
  (∀ c, s.lift c = s) ∧ (∀ j x, s.subst j x = s)

theorem run_reds (n : Nat) : ∀ t, Reds [] t (t.run n) := by
  induction n with
  | zero => intro t; exact .refl _
  | succ n ih =>
      intro t
      simp only [Raw.run]
      cases hs : t.step with
      | none => exact .refl _
      | some t' => exact .step (step_sound t t' hs) (ih t')

theorem staging (C : Raw → Raw) (hC : ∀ {a b : Raw}, Red [] a b → Red [] (C a) (C b))
    (t : Raw) (n m k : Nat) : ∃ c, Reds [] ((C (t.run n)).run m) c ∧ Reds [] ((C t).run k) c := by
  have h1 : Reds [] (C t) ((C (t.run n)).run m) :=
    (Reds.map C hC (run_reds n t)).trans (run_reds m _)
  exact confluence h1 (run_reds k _)

def Raw.Normal (context : Context) (t : Raw) : Prop := ∀ t', Red context t t' → False

theorem reds_normal {context : Context} {a b : Raw} (h : Reds context a b)
    (ha : a.Normal context) : b = a := by
  cases h with
  | refl => rfl
  | step r _ => exact absurd r (ha _)

theorem staging_normal (C : Raw → Raw) (hC : ∀ {a b : Raw}, Red [] a b → Red [] (C a) (C b))
    (t : Raw) (n m k : Nat) (h1 : ((C (t.run n)).run m).Normal [])
    (h2 : ((C t).run k).Normal []) :
    (C (t.run n)).run m = (C t).run k := by
  obtain ⟨c, hc1, hc2⟩ := staging C hC t n m k
  rw [← reds_normal hc1 h1, ← reds_normal hc2 h2]

def Raw.isData : Raw → Bool
  | .lit _ => true
  | .unit => true
  | .pair u v => u.isData && v.isData
  | .app .first v => v.isData
  | .app .second v => v.isData
  | _ => false

theorem data_normal (context : Context) (t : Raw) (h : t.isData = true) :
    t.Normal context := by
  induction t with
  | pair u v ihu ihv =>
      intro t' r
      simp only [Raw.isData, Bool.and_eq_true] at h
      cases r with
      | fail hf => rcases hasFailingPart_pair hf with rfl | rfl <;> simp [Raw.isData] at h
      | inPairLeft r => exact ihu h.1 _ r
      | inPairRight r => exact ihv h.2 _ r
  | app f v ihf ihv =>
      intro t' r
      cases f <;> simp [Raw.isData] at h
      all_goals cases r with
        | apply _ _ ha => simp [Raw.apply] at ha
        | fail hf => rcases hasFailingPart_app hf with hf | rfl <;> simp_all [Raw.isData]
        | known hk => cases v <;> simp [Raw.hasPassed, Raw.isCheck] at hk
        | inAppFn r => cases r with
          | fail hf => cases hf
        | inAppArg r => exact ihv h _ r
  | _ =>
      intro t' r
      first
        | (cases r with
            | fail hf => cases hf)
        | simp [Raw.isData] at h

theorem staging_data (C : Raw → Raw) (hC : ∀ {a b : Raw}, Red [] a b → Red [] (C a) (C b))
    (t : Raw) (n m k : Nat) (h1 : ((C (t.run n)).run m).isData = true)
    (h2 : ((C t).run k).isData = true) : (C (t.run n)).run m = (C t).run k :=
  staging_normal C hC t n m k (data_normal _ _ h1) (data_normal _ _ h2)

end Core
