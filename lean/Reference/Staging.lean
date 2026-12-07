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

theorem reds_subst (t : Raw) {s s' : Raw} (h : Reds s s') (j : Nat) :
    Reds (t.subst j s) (t.subst j s') := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact (par_reds (par_subst (par_refl t) j _ _ (red_par r))).trans ih

theorem define_unused (value body : Raw) :
    Reds (.define (value.lift 0) body) (body.subst 0 value) := by
  refine .step .unfold (reds_subst body (.single ?_) 0)
  have h := Red.unfold (value := value.lift 0) (body := value.lift 0)
  rwa [lift_subst_self] at h

theorem meeting_as_definition (label : String) (value body : Raw) :
    ∃ c, Reds (.define (value.lift 0) body) c ∧
      Reds (.app (.opened label body) (.filled label value)) c :=
  ⟨_, define_unused value body, .single .meet⟩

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
  | .filled _ content => content.isData
  | .empty => true
  | .merge left right => left != .empty && right != .empty && left.isData && right.isData
  | _ => false

theorem data_normal (t : Raw) (h : t.isData = true) : t.Normal := by
  induction t with
  | filled label content ih =>
      intro t' r
      simp only [Raw.isData] at h
      cases r with
      | inFilled r => exact ih h _ r
  | merge left right ihl ihr =>
      intro t' r
      simp only [Raw.isData, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      cases r with
      | unitLeft => exact h.1.1.1 rfl
      | unitRight => exact h.1.1.2 rfl
      | inMergeLeft r => exact ihl h.1.2 _ r
      | inMergeRight r => exact ihr h.2 _ r
  | empty => intro t' r; cases r
  | _ => simp [Raw.isData] at h

theorem staging_data (C : Raw → Raw) (hC : ∀ {a b : Raw}, Red a b → Red (C a) (C b))
    (t : Raw) (n m k : Nat) (h1 : ((C (t.run n)).run m).isData = true)
    (h2 : ((C t).run k).isData = true) : (C (t.run n)).run m = (C t).run k :=
  staging_normal C hC t n m k (data_normal _ h1) (data_normal _ h2)

end Core
