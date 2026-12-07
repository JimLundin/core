import Reference.Rules
import Reference.Confluence

namespace Core

def Raw.Closed (s : Raw) : Prop :=
  (∀ c, s.lift c = s) ∧ (∀ j x, s.subst j x = s)

theorem run_reds (n : Nat) : ∀ t, Reds t (t.run n) := by
  induction n with
  | zero => intro t; exact .refl _
  | succ n ih =>
      intro t
      simp only [Raw.run]
      cases hs : t.step with
      | none => exact .refl _
      | some t' => exact .step (step_sound t t' hs) (ih t')

theorem staging (C : Raw → Raw) (hC : ∀ {a b : Raw}, Red a b → Red (C a) (C b))
    (t : Raw) (n m k : Nat) : ∃ c, Reds ((C (t.run n)).run m) c ∧ Reds ((C t).run k) c := by
  have h1 : Reds (C t) ((C (t.run n)).run m) :=
    (Reds.map C hC (run_reds n t)).trans (run_reds m _)
  exact confluence h1 (run_reds k _)

def Raw.Normal (t : Raw) : Prop := ∀ t', Red t t' → False

theorem reds_normal {a b : Raw} (h : Reds a b) (ha : a.Normal) : b = a := by
  cases h with
  | refl => rfl
  | step r _ => exact absurd r (ha _)

theorem staging_normal (C : Raw → Raw) (hC : ∀ {a b : Raw}, Red a b → Red (C a) (C b))
    (t : Raw) (n m k : Nat) (h1 : ((C (t.run n)).run m).Normal)
    (h2 : ((C t).run k).Normal) :
    (C (t.run n)).run m = (C t).run k := by
  obtain ⟨c, hc1, hc2⟩ := staging C hC t n m k
  rw [← reds_normal hc1 h1, ← reds_normal hc2 h2]

def Raw.isData : Raw → Bool
  | .index _ => true
  | .empty => true
  | .entry _ value rest => value.isData && rest.isData
  | .app f v => f.headIsIndex && f.isData && v.isData
  | _ => false

theorem data_normal (t : Raw) (h : t.isData = true) : t.Normal := by
  induction t with
  | entry label value rest ihv ihr =>
      intro t' r
      simp only [Raw.isData, Bool.and_eq_true] at h
      cases r with
      | inEntryValue r => exact ihv h.1 _ r
      | inEntryRest r => exact ihr h.2 _ r
  | app f v ihf ihv =>
      intro t' r
      simp only [Raw.isData, Bool.and_eq_true] at h
      cases r with
      | inAppFn r => exact ihf h.1.2 _ r
      | inAppArg r => exact ihv h.2 _ r
      | _ => simp [Raw.headIsIndex] at h
  | index label => intro t' r; cases r
  | empty => intro t' r; cases r
  | _ => simp [Raw.isData] at h

theorem staging_data (C : Raw → Raw) (hC : ∀ {a b : Raw}, Red a b → Red (C a) (C b))
    (t : Raw) (n m k : Nat) (h1 : ((C (t.run n)).run m).isData = true)
    (h2 : ((C t).run k).isData = true) : (C (t.run n)).run m = (C t).run k :=
  staging_normal C hC t n m k (data_normal _ h1) (data_normal _ h2)

end Core
