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
  | meet f v ihf ihv => intro c d h; simp [Raw.lift, ihf c d h, ihv c d h]
  | merge u v ihu ihv => intro c d h; simp [Raw.lift, ihu c d h, ihv c d h]
  | filled label b ih => intro c d h; simp [Raw.lift, ih (c + 1) (d + 1) (by omega)]
  | _ => intro c d h; simp [Raw.lift]

theorem lift_subst_self (t : Raw) : ∀ (c : Nat) (s : Raw), (t.lift c).subst c s = t := by
  induction t with
  | name n =>
      intro c s
      simp only [Raw.lift]
      split <;> simp only [Raw.subst] <;> repeat' split
      all_goals first | omega | rfl
  | opened label b ih => intro c s; simp [Raw.lift, Raw.subst, ih]
  | meet f v ihf ihv => intro c s; simp [Raw.lift, Raw.subst, ihf, ihv]
  | merge u v ihu ihv => intro c s; simp [Raw.lift, Raw.subst, ihu, ihv]
  | filled label b ih => intro c s; simp [Raw.lift, Raw.subst, ih]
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
  | meet f v ihf ihv => intro c j s h; simp [Raw.lift, Raw.subst, ihf c j s h, ihv c j s h]
  | merge u v ihu ihv => intro c j s h; simp [Raw.lift, Raw.subst, ihu c j s h, ihv c j s h]
  | filled label b ih =>
      intro c j s h
      simp [Raw.lift, Raw.subst, ← ih (c + 1) (j + 1) (s.lift 0) (by omega),
        lift_lift s 0 c (by omega)]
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
  | meet f v ihf ihv => intro j c s h; simp [Raw.lift, Raw.subst, ihf j c s h, ihv j c s h]
  | merge u v ihu ihv => intro j c s h; simp [Raw.lift, Raw.subst, ihu j c s h, ihv j c s h]
  | filled label b ih =>
      intro j c s h
      simp [Raw.lift, Raw.subst, ih (j + 1) (c + 1) (s.lift 0) (by omega),
        lift_lift s 0 c (by omega)]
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
  | meet f u ihf ihu => intro k j v s h; simp [Raw.subst, ihf k j v s h, ihu k j v s h]
  | merge u w ihu ihw => intro k j v s h; simp [Raw.subst, ihu k j v s h, ihw k j v s h]
  | filled label b ih =>
      intro k j v s h
      simp [Raw.subst, ih (k + 1) (j + 1) (v.lift 0) (s.lift 0) (by omega),
        lift_lift s 0 k (by omega), lift_subst_lo v 0 j s (by omega)]
  | _ => intro k j v s h; simp [Raw.subst]

theorem held_lift (label : String) (content : Raw) (c : Nat) :
    (Raw.held label content).lift c = Raw.held label (content.lift (c + 1)) := by
  simp [Raw.held, Raw.lift]

theorem held_subst (label : String) (content : Raw) (j : Nat) (s : Raw) :
    (Raw.held label content).subst j s = Raw.held label (content.subst (j + 1) (s.lift 0)) := by
  simp [Raw.held, Raw.subst]

theorem unrolled_lift (label : String) (content : Raw) (c : Nat) :
    (Raw.unrolled label content).lift c = Raw.unrolled label (content.lift (c + 1)) := by
  simp [Raw.unrolled, lift_subst_hi content 0 c _ (Nat.zero_le c), held_lift]

theorem unrolled_subst (label : String) (content : Raw) (j : Nat) (s : Raw) :
    (Raw.unrolled label content).subst j s =
      Raw.unrolled label (content.subst (j + 1) (s.lift 0)) := by
  simp [Raw.unrolled, subst_subst content 0 j _ s (Nat.zero_le j), held_subst]

end Core
