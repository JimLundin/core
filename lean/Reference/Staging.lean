import Reference.Rules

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
        | (simp only [Raw.subst, hs.2]; repeat' split) <;> first | omega | rfl | (congr 1; omega)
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

end Core
