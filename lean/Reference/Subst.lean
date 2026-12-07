import Reference.Calculus

namespace Core

theorem lift_lift (t : Raw) : ∀ (c d : Nat), c ≤ d →
    (t.lift c).lift (d + 1) = (t.lift d).lift c := by
  induction t with
  | name n =>
      intro c d h
      simp only [Raw.lift]
      repeat' split
      all_goals first | omega | (simp only [Raw.lift]; repeat' split) <;> first | omega | rfl
  | opened label b ih => intro c d h; simp [Raw.lift, ih (c + 1) (d + 1) (by omega)]
  | app f v ihf ihv => intro c d h; simp [Raw.lift, ihf c d h, ihv c d h]
  | merge u v ihu ihv => intro c d h; simp [Raw.lift, ihu c d h, ihv c d h]
  | filled label u ihu => intro c d h; simp [Raw.lift, ihu c d h]
  | define v b ihv ihb =>
      intro c d h; simp [Raw.lift, ihv (c + 1) (d + 1) (by omega), ihb (c + 1) (d + 1) (by omega)]
  | _ => intro c d h; simp [Raw.lift]

theorem lift_subst_self (t : Raw) : ∀ (c : Nat) (s : Raw), (t.lift c).subst c s = t := by
  induction t with
  | name n =>
      intro c s
      simp only [Raw.lift]
      split <;> simp only [Raw.subst] <;> repeat' split
      all_goals first | omega | rfl
  | opened label b ih => intro c s; simp [Raw.lift, Raw.subst, ih]
  | app f v ihf ihv => intro c s; simp [Raw.lift, Raw.subst, ihf, ihv]
  | merge u v ihu ihv => intro c s; simp [Raw.lift, Raw.subst, ihu, ihv]
  | filled label u ihu => intro c s; simp [Raw.lift, Raw.subst, ihu]
  | define v b ihv ihb => intro c s; simp [Raw.lift, Raw.subst, ihv, ihb]
  | _ => intro c s; simp [Raw.lift, Raw.subst]

theorem lift_subst_lo (t : Raw) : ∀ (c j : Nat) (s : Raw), c ≤ j →
    (t.lift c).subst (j + 1) (s.lift c) = (t.subst j s).lift c := by
  induction t with
  | name n =>
      intro c j s h
      simp only [Raw.lift, Raw.subst]
      repeat' split
      all_goals first
        | omega
        | rfl
        | (simp only [Raw.lift, Raw.subst]; repeat' split) <;>
            first | omega | rfl | (congr 1; omega)
  | opened label b ih =>
      intro c j s h
      simp [Raw.lift, Raw.subst, ← ih (c + 1) (j + 1) (s.lift 0) (by omega),
        lift_lift s 0 c (by omega)]
  | app f v ihf ihv => intro c j s h; simp [Raw.lift, Raw.subst, ihf c j s h, ihv c j s h]
  | merge u v ihu ihv => intro c j s h; simp [Raw.lift, Raw.subst, ihu c j s h, ihv c j s h]
  | filled label u ihu => intro c j s h; simp [Raw.lift, Raw.subst, ihu c j s h]
  | define v b ihv ihb =>
      intro c j s h
      simp [Raw.lift, Raw.subst, ← ihv (c + 1) (j + 1) (s.lift 0) (by omega),
        ← ihb (c + 1) (j + 1) (s.lift 0) (by omega), lift_lift s 0 c (by omega)]
  | _ => intro c j s h; simp [Raw.lift, Raw.subst]

theorem lift_subst_hi (t : Raw) : ∀ (j c : Nat) (s : Raw), j ≤ c →
    (t.subst j s).lift c = (t.lift (c + 1)).subst j (s.lift c) := by
  induction t with
  | name n =>
      intro j c s h
      simp only [Raw.lift, Raw.subst]
      repeat' split
      all_goals first
        | omega
        | rfl
        | (simp only [Raw.lift, Raw.subst]; repeat' split) <;>
            first | omega | rfl | (congr 1; omega)
  | opened label b ih =>
      intro j c s h
      simp [Raw.lift, Raw.subst, ih (j + 1) (c + 1) (s.lift 0) (by omega),
        lift_lift s 0 c (by omega)]
  | app f v ihf ihv => intro j c s h; simp [Raw.lift, Raw.subst, ihf j c s h, ihv j c s h]
  | merge u v ihu ihv => intro j c s h; simp [Raw.lift, Raw.subst, ihu j c s h, ihv j c s h]
  | filled label u ihu => intro j c s h; simp [Raw.lift, Raw.subst, ihu j c s h]
  | define v b ihv ihb =>
      intro j c s h
      simp [Raw.lift, Raw.subst, ihv (j + 1) (c + 1) (s.lift 0) (by omega),
        ihb (j + 1) (c + 1) (s.lift 0) (by omega), lift_lift s 0 c (by omega)]
  | _ => intro j c s h; simp [Raw.lift, Raw.subst]

theorem subst_subst (t : Raw) : ∀ (k j : Nat) (v s : Raw), k ≤ j →
    (t.subst k v).subst j s = (t.subst (j + 1) (s.lift k)).subst k (v.subst j s) := by
  induction t with
  | name n =>
      intro k j v s h
      simp only [Raw.subst]
      repeat' split
      all_goals first
        | omega
        | rfl
        | (simp only [Raw.subst, lift_subst_self]; repeat' split) <;> first | omega | rfl
  | opened label b ih =>
      intro k j v s h
      simp [Raw.subst, ih (k + 1) (j + 1) (v.lift 0) (s.lift 0) (by omega),
        lift_lift s 0 k (by omega), lift_subst_lo v 0 j s (by omega)]
  | app f u ihf ihu => intro k j v s h; simp [Raw.subst, ihf k j v s h, ihu k j v s h]
  | merge u w ihu ihw => intro k j v s h; simp [Raw.subst, ihu k j v s h, ihw k j v s h]
  | filled label u ihu => intro k j v s h; simp [Raw.subst, ihu k j v s h]
  | define u b ihu ihb =>
      intro k j v s h
      simp [Raw.subst, ihu (k + 1) (j + 1) (v.lift 0) (s.lift 0) (by omega),
        ihb (k + 1) (j + 1) (v.lift 0) (s.lift 0) (by omega),
        lift_lift s 0 k (by omega), lift_subst_lo v 0 j s (by omega)]
  | _ => intro k j v s h; simp [Raw.subst]

end Core
