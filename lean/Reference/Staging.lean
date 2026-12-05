import Reference.Rules
import Reference.Confluence

namespace Core

def Raw.Closed (s : Raw) : Prop :=
  (∀ c, s.lift c = s) ∧ (∀ j x, s.subst j x = s)

theorem lift_subst_closed (s : Raw) (hs : s.Closed) (t : Raw) :
    ∀ (c j : Nat), c ≤ j → (t.lift c).subst (j + 1) s = (t.subst j s).lift c := by
  induction t with
  | name n =>
      intro c j h
      simp only [Raw.lift, Raw.subst]
      repeat' split
      all_goals first
        | omega
        | (simp only [Raw.lift, Raw.subst, hs.1]; repeat' split) <;> first | omega | rfl | (congr 1; omega)
  | fn b ih => intro c j h; simp [Raw.lift, Raw.subst, hs.1, ih (c + 1) (j + 1) (by omega)]
  | fnPair b ih => intro c j h; simp [Raw.lift, Raw.subst, hs.1, ih (c + 2) (j + 2) (by omega)]
  | block f g ihf ihg => intro c j h; simp [Raw.lift, Raw.subst, ihf c j h, ihg c j h]
  | app f v ihf ihv => intro c j h; simp [Raw.lift, Raw.subst, ihf c j h, ihv c j h]
  | pair u v ihu ihv => intro c j h; simp [Raw.lift, Raw.subst, ihu c j h, ihv c j h]
  | define v b ihv ihb =>
      intro c j h
      simp [Raw.lift, Raw.subst, hs.1, ihv (c + 1) (j + 1) (by omega), ihb (c + 1) (j + 1) (by omega)]
  | orElse a b iha ihb => intro c j h; simp [Raw.lift, Raw.subst, iha c j h, ihb c j h]
  | _ => intro c j h; simp [Raw.lift, Raw.subst]

theorem subst_subst_closed (s : Raw) (hs : s.Closed) (t : Raw) :
    ∀ (k j : Nat) (v : Raw), k ≤ j →
      (t.subst k v).subst j s = (t.subst (j + 1) s).subst k (v.subst j s) := by
  induction t with
  | name n =>
      intro k j v h
      simp only [Raw.subst]
      repeat' split
      all_goals first
        | omega
        | rfl
        | (simp only [Raw.subst, hs.2]; repeat' split) <;> first | omega | rfl
  | fn b ih =>
      intro k j v h
      simp [Raw.subst, hs.1, ih (k + 1) (j + 1) (v.lift 0) (by omega),
        lift_subst_closed s hs v 0 j (by omega)]
  | fnPair b ih =>
      intro k j v h
      simp [Raw.subst, hs.1, ih (k + 2) (j + 2) ((v.lift 0).lift 0) (by omega),
        lift_subst_closed s hs v 0 j (by omega),
        lift_subst_closed s hs (v.lift 0) 0 (j + 1) (by omega)]
  | block f g ihf ihg => intro k j v h; simp [Raw.subst, ihf k j v h, ihg k j v h]
  | app f u ihf ihu => intro k j v h; simp [Raw.subst, ihf k j v h, ihu k j v h]
  | pair u w ihu ihw => intro k j v h; simp [Raw.subst, ihu k j v h, ihw k j v h]
  | define u b ihu ihb =>
      intro k j v h
      simp [Raw.subst, hs.1, ihu (k + 1) (j + 1) (v.lift 0) (by omega),
        ihb (k + 1) (j + 1) (v.lift 0) (by omega), lift_subst_closed s hs v 0 j (by omega)]
  | orElse a b iha ihb => intro k j v h; simp [Raw.subst, iha k j v h, ihb k j v h]
  | _ => intro k j v h; simp [Raw.subst]

theorem supply_S (s : Raw) (hs : s.Closed) (b v : Raw) (j : Nat) :
    (b.subst 0 v).subst j s = (b.subst (j + 1) s).subst 0 (v.subst j s) :=
  subst_subst_closed s hs b 0 j v (by omega)

theorem supply_D (s : Raw) (hs : s.Closed) (v b : Raw) (j : Nat) :
    (b.subst 0 (.define v v)).subst j s
      = (b.subst (j + 1) s).subst 0 (.define (v.subst (j + 1) s) (v.subst (j + 1) s)) := by
  rw [subst_subst_closed s hs b 0 j _ (by omega)]
  simp [Raw.subst, hs.1]

theorem supply_B_first (s f u : Raw) (j : Nat) :
    (Raw.app f u).subst j s = .app (f.subst j s) (u.subst j s) := rfl

theorem red_subst {t t' : Raw} (h : Red t t') (j : Nat) {s : Raw} (hs : s.isValue = true) :
    Reds (t.subst j s) (t'.subst j s) :=
  par_reds (par_subst (red_par h) j s s hs (par_refl s))

theorem reds_subst {t t' : Raw} (h : Reds t t') (j : Nat) {s : Raw} (hs : s.isValue = true) :
    Reds (t.subst j s) (t'.subst j s) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact (red_subst r j hs).trans ih

theorem run_reds (n : Nat) : ∀ t, Reds t (t.run n) := by
  induction n with
  | zero => intro t; exact .refl _
  | succ n ih =>
      intro t
      simp only [Raw.run]
      cases hs : t.step with
      | none => exact .refl _
      | some t' => exact .step (step_sound t t' hs) (ih t')

theorem staging (t s : Raw) (hs : s.isValue = true) (n m k : Nat) :
    ∃ c, Reds (((t.run n).supply s).run m) c ∧ Reds ((t.supply s).run k) c := by
  have h1 : Reds (t.supply s) (((t.run n).supply s).run m) :=
    (reds_subst (run_reds n t) 0 hs).trans (run_reds m _)
  exact confluence h1 (run_reds k _)

def Raw.Normal (t : Raw) : Prop := ∀ t', Red t t' → False

theorem reds_normal {a b : Raw} (h : Reds a b) (ha : a.Normal) : b = a := by
  cases h with
  | refl => rfl
  | step r _ => exact absurd r (ha _)

theorem staging_normal (t s : Raw) (hs : s.isValue = true) (n m k : Nat)
    (h1 : (((t.run n).supply s).run m).Normal) (h2 : ((t.supply s).run k).Normal) :
    ((t.run n).supply s).run m = (t.supply s).run k := by
  obtain ⟨c, hc1, hc2⟩ := staging t s hs n m k
  rw [← reds_normal hc1 h1, ← reds_normal hc2 h2]

def Raw.isData : Raw → Bool
  | .lit _ => true
  | .unit => true
  | .pair u v => u.isData && v.isData
  | .app .first v => v.isData
  | .app .second v => v.isData
  | _ => false

theorem data_normal (t : Raw) (h : t.isData = true) : t.Normal := by
  induction t with
  | pair u v ihu ihv =>
      intro t' r
      simp only [Raw.isData, Bool.and_eq_true] at h
      cases r with
      | failLeft => simp [Raw.isData] at h
      | failRight => simp [Raw.isData] at h
      | inPairLeft r => exact ihu h.1 _ r
      | inPairRight r => exact ihv h.2 _ r
  | app f v ihf ihv =>
      intro t' r
      cases f <;> simp [Raw.isData] at h
      all_goals cases r with
        | apply _ _ ha => simp [Raw.apply] at ha
        | failArg => simp [Raw.isData] at h
        | inAppFn r => cases r
        | inAppArg r => exact ihv h _ r
  | _ => intro t' r; first | cases r; done | simp [Raw.isData] at h

theorem staging_data (t s : Raw) (hs : s.isValue = true) (n m k : Nat)
    (h1 : (((t.run n).supply s).run m).isData = true) (h2 : ((t.supply s).run k).isData = true) :
    ((t.run n).supply s).run m = (t.supply s).run k :=
  staging_normal t s hs n m k (data_normal _ h1) (data_normal _ h2)

end Core
