import Reference.Calculus

namespace Core

theorem liftReply_lift (t : Raw) :
    ∀ (c d : Nat), (t.lift c).liftReply d = (t.liftReply d).lift c := by
  induction t with
  | name n => intro c d; simp only [Raw.lift]; split <;> simp [Raw.liftReply, Raw.lift, *]
  | reply a n =>
      intro c d
      simp only [Raw.liftReply]
      split <;> simp_all [Raw.liftReply, Raw.lift]
  | fn b ih => intro c d; simp [Raw.lift, Raw.liftReply, ih]
  | fnPair b ih => intro c d; simp [Raw.lift, Raw.liftReply, ih]
  | fnOf a b ih => intro c d; simp [Raw.lift, Raw.liftReply, ih]
  | block f g ihf ihg => intro c d; simp [Raw.lift, Raw.liftReply, ihf, ihg]
  | app f v ihf ihv => intro c d; simp [Raw.lift, Raw.liftReply, ihf, ihv]
  | pair u v ihu ihv => intro c d; simp [Raw.lift, Raw.liftReply, ihu, ihv]
  | define v b ihv ihb => intro c d; simp [Raw.lift, Raw.liftReply, ihv, ihb]
  | _ => intro c d; rfl

theorem liftReply_liftReply (t : Raw) : ∀ (c d : Nat), c ≤ d →
    (t.liftReply c).liftReply (d + 1) = (t.liftReply d).liftReply c := by
  induction t with
  | reply a n =>
      intro c d h
      simp only [Raw.liftReply]
      repeat' split
      all_goals first
        | omega
        | (simp only [Raw.liftReply]; repeat' split) <;> first | omega | rfl
  | fn b ih => intro c d h; simp [Raw.liftReply, ih c d h]
  | fnPair b ih => intro c d h; simp [Raw.liftReply, ih c d h]
  | fnOf a b ih => intro c d h; simp [Raw.liftReply, ih (c + 1) (d + 1) (by omega)]
  | block f g ihf ihg => intro c d h; simp [Raw.liftReply, ihf c d h, ihg c d h]
  | app f v ihf ihv => intro c d h; simp [Raw.liftReply, ihf c d h, ihv c d h]
  | pair u v ihu ihv => intro c d h; simp [Raw.liftReply, ihu c d h, ihv c d h]
  | define v b ihv ihb => intro c d h; simp [Raw.liftReply, ihv c d h, ihb c d h]
  | _ => intro c d h; rfl

theorem subst_liftReply (t : Raw) : ∀ (j d : Nat) (s : Raw),
    (t.subst j s).liftReply d = (t.liftReply d).subst j (s.liftReply d) := by
  induction t with
  | name n =>
      intro j d s
      simp only [Raw.subst]
      repeat' split
      all_goals simp [Raw.liftReply, Raw.subst, *]
  | reply a n =>
      intro j d s
      simp only [Raw.liftReply]
      split <;> simp_all [Raw.liftReply, Raw.subst]
  | fn b ih => intro j d s; simp [Raw.subst, Raw.liftReply, ih, liftReply_lift]
  | fnPair b ih => intro j d s; simp [Raw.subst, Raw.liftReply, ih, liftReply_lift]
  | fnOf a b ih =>
      intro j d s
      simp [Raw.subst, Raw.liftReply, ih, liftReply_liftReply s 0 d (Nat.zero_le _)]
  | block f g ihf ihg => intro j d s; simp [Raw.subst, Raw.liftReply, ihf, ihg]
  | app f v ihf ihv => intro j d s; simp [Raw.subst, Raw.liftReply, ihf, ihv]
  | pair u v ihu ihv => intro j d s; simp [Raw.subst, Raw.liftReply, ihu, ihv]
  | define v b ihv ihb => intro j d s; simp [Raw.subst, Raw.liftReply, ihv, ihb, liftReply_lift]
  | _ => intro j d s; rfl

theorem lift_lift (t : Raw) : ∀ (c d : Nat), c ≤ d →
    (t.lift c).lift (d + 1) = (t.lift d).lift c := by
  induction t with
  | name n =>
      intro c d h
      simp only [Raw.lift]
      repeat' split
      all_goals first | omega | (simp only [Raw.lift]; repeat' split) <;> first | omega | rfl
  | fn b ih => intro c d h; simp [Raw.lift, ih (c + 1) (d + 1) (by omega)]
  | fnPair b ih => intro c d h; simp [Raw.lift, ih (c + 2) (d + 2) (by omega)]
  | fnOf a b ih => intro c d h; simp [Raw.lift, ih c d h]
  | block f g ihf ihg => intro c d h; simp [Raw.lift, ihf c d h, ihg c d h]
  | app f v ihf ihv => intro c d h; simp [Raw.lift, ihf c d h, ihv c d h]
  | pair u v ihu ihv => intro c d h; simp [Raw.lift, ihu c d h, ihv c d h]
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
  | fn b ih => intro c s; simp [Raw.lift, Raw.subst, ih]
  | fnPair b ih => intro c s; simp [Raw.lift, Raw.subst, ih]
  | fnOf a b ih => intro c s; simp [Raw.lift, Raw.subst, ih]
  | block f g ihf ihg => intro c s; simp [Raw.lift, Raw.subst, ihf, ihg]
  | app f v ihf ihv => intro c s; simp [Raw.lift, Raw.subst, ihf, ihv]
  | pair u v ihu ihv => intro c s; simp [Raw.lift, Raw.subst, ihu, ihv]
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
  | fn b ih =>
      intro c j s h
      simp [Raw.lift, Raw.subst, ← ih (c + 1) (j + 1) (s.lift 0) (by omega),
        lift_lift s 0 c (by omega)]
  | fnPair b ih =>
      intro c j s h
      simp [Raw.lift, Raw.subst, ← ih (c + 2) (j + 2) ((s.lift 0).lift 0) (by omega),
        lift_lift s 0 c (by omega), lift_lift (s.lift 0) 0 (c + 1) (by omega)]
  | fnOf a b ih =>
      intro c j s h
      simp [Raw.lift, Raw.subst, ← ih c j (s.liftReply 0) h, liftReply_lift]
  | block f g ihf ihg => intro c j s h; simp [Raw.lift, Raw.subst, ihf c j s h, ihg c j s h]
  | app f v ihf ihv => intro c j s h; simp [Raw.lift, Raw.subst, ihf c j s h, ihv c j s h]
  | pair u v ihu ihv => intro c j s h; simp [Raw.lift, Raw.subst, ihu c j s h, ihv c j s h]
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
  | fn b ih =>
      intro j c s h
      simp [Raw.lift, Raw.subst, ih (j + 1) (c + 1) (s.lift 0) (by omega),
        lift_lift s 0 c (by omega)]
  | fnPair b ih =>
      intro j c s h
      simp [Raw.lift, Raw.subst, ih (j + 2) (c + 2) ((s.lift 0).lift 0) (by omega),
        lift_lift s 0 c (by omega), lift_lift (s.lift 0) 0 (c + 1) (by omega)]
  | fnOf a b ih =>
      intro j c s h
      simp [Raw.lift, Raw.subst, ih j c (s.liftReply 0) h, liftReply_lift]
  | block f g ihf ihg => intro j c s h; simp [Raw.lift, Raw.subst, ihf j c s h, ihg j c s h]
  | app f v ihf ihv => intro j c s h; simp [Raw.lift, Raw.subst, ihf j c s h, ihv j c s h]
  | pair u v ihu ihv => intro j c s h; simp [Raw.lift, Raw.subst, ihu j c s h, ihv j c s h]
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
  | fn b ih =>
      intro k j v s h
      simp [Raw.subst, ih (k + 1) (j + 1) (v.lift 0) (s.lift 0) (by omega),
        lift_lift s 0 k (by omega), lift_subst_lo v 0 j s (by omega)]
  | fnPair b ih =>
      intro k j v s h
      simp [Raw.subst, ih (k + 2) (j + 2) ((v.lift 0).lift 0) ((s.lift 0).lift 0) (by omega),
        lift_lift s 0 k (by omega), lift_lift (s.lift 0) 0 (k + 1) (by omega),
        lift_subst_lo (v.lift 0) 0 (j + 1) (s.lift 0) (by omega), lift_subst_lo v 0 j s (by omega)]
  | fnOf a b ih =>
      intro k j v s h
      simp [Raw.subst, ih k j (v.liftReply 0) (s.liftReply 0) h, liftReply_lift, subst_liftReply]
  | block f g ihf ihg => intro k j v s h; simp [Raw.subst, ihf k j v s h, ihg k j v s h]
  | app f u ihf ihu => intro k j v s h; simp [Raw.subst, ihf k j v s h, ihu k j v s h]
  | pair u w ihu ihw => intro k j v s h; simp [Raw.subst, ihu k j v s h, ihw k j v s h]
  | define u b ihu ihb =>
      intro k j v s h
      simp [Raw.subst, ihu (k + 1) (j + 1) (v.lift 0) (s.lift 0) (by omega),
        ihb (k + 1) (j + 1) (v.lift 0) (s.lift 0) (by omega),
        lift_lift s 0 k (by omega), lift_subst_lo v 0 j s (by omega)]
  | _ => intro k j v s h; simp [Raw.subst]

theorem liftReply_substReply_self (t : Raw) : ∀ (c : Nat) (s : Raw),
    (t.liftReply c).substReply c s = t := by
  induction t with
  | reply a n =>
      intro c s
      simp only [Raw.liftReply]
      split <;> simp only [Raw.substReply] <;> repeat' split
      all_goals first | omega | rfl
  | fn b ih => intro c s; simp [Raw.liftReply, Raw.substReply, ih]
  | fnPair b ih => intro c s; simp [Raw.liftReply, Raw.substReply, ih]
  | fnOf a b ih => intro c s; simp [Raw.liftReply, Raw.substReply, ih]
  | block f g ihf ihg => intro c s; simp [Raw.liftReply, Raw.substReply, ihf, ihg]
  | app f v ihf ihv => intro c s; simp [Raw.liftReply, Raw.substReply, ihf, ihv]
  | pair u v ihu ihv => intro c s; simp [Raw.liftReply, Raw.substReply, ihu, ihv]
  | define v b ihv ihb => intro c s; simp [Raw.liftReply, Raw.substReply, ihv, ihb]
  | _ => intro c s; simp [Raw.liftReply, Raw.substReply]

theorem lift_substReply (t : Raw) : ∀ (c j : Nat) (s : Raw),
    (t.substReply j s).lift c = (t.lift c).substReply j (s.lift c) := by
  induction t with
  | name n => intro c j s; simp only [Raw.lift]; split <;> simp [Raw.substReply, Raw.lift, *]
  | reply a n =>
      intro c j s
      simp only [Raw.substReply]
      repeat' split
      all_goals simp [Raw.lift, Raw.substReply, *]
  | fn b ih =>
      intro c j s
      simp [Raw.lift, Raw.substReply, ih, lift_lift s 0 c (Nat.zero_le _)]
  | fnPair b ih =>
      intro c j s
      simp [Raw.lift, Raw.substReply, ih, lift_lift s 0 c (Nat.zero_le _),
        lift_lift (s.lift 0) 0 (c + 1) (Nat.zero_le _)]
  | fnOf a b ih => intro c j s; simp [Raw.lift, Raw.substReply, ih, liftReply_lift]
  | block f g ihf ihg => intro c j s; simp [Raw.lift, Raw.substReply, ihf, ihg]
  | app f v ihf ihv => intro c j s; simp [Raw.lift, Raw.substReply, ihf, ihv]
  | pair u v ihu ihv => intro c j s; simp [Raw.lift, Raw.substReply, ihu, ihv]
  | define v b ihv ihb =>
      intro c j s
      simp [Raw.lift, Raw.substReply, ihv, ihb, lift_lift s 0 c (Nat.zero_le _)]
  | _ => intro c j s; simp [Raw.lift, Raw.substReply]

theorem liftReply_substReply_lo (t : Raw) : ∀ (c j : Nat) (s : Raw), c ≤ j →
    (t.liftReply c).substReply (j + 1) (s.liftReply c) = (t.substReply j s).liftReply c := by
  induction t with
  | reply a n =>
      intro c j s h
      simp only [Raw.liftReply, Raw.substReply]
      repeat' split
      all_goals first
        | omega
        | rfl
        | (simp only [Raw.liftReply, Raw.substReply]; repeat' split) <;>
            first | omega | rfl | (congr 1; omega)
  | fn b ih => intro c j s h; simp [Raw.liftReply, Raw.substReply, ← ih c j _ h, liftReply_lift]
  | fnPair b ih =>
      intro c j s h; simp [Raw.liftReply, Raw.substReply, ← ih c j _ h, liftReply_lift]
  | fnOf a b ih =>
      intro c j s h
      simp [Raw.liftReply, Raw.substReply, ← ih (c + 1) (j + 1) (s.liftReply 0) (by omega),
        liftReply_liftReply s 0 c (by omega)]
  | block f g ihf ihg =>
      intro c j s h
      simp [Raw.liftReply, Raw.substReply, ihf c j s h, ihg c j s h]
  | app f v ihf ihv => intro c j s h; simp [Raw.liftReply, Raw.substReply, ihf c j s h, ihv c j s h]
  | pair u v ihu ihv =>
      intro c j s h
      simp [Raw.liftReply, Raw.substReply, ihu c j s h, ihv c j s h]
  | define v b ihv ihb =>
      intro c j s h
      simp [Raw.liftReply, Raw.substReply, ← ihv c j _ h, ← ihb c j _ h, liftReply_lift]
  | _ => intro c j s h; simp [Raw.liftReply, Raw.substReply]

theorem liftReply_substReply_hi (t : Raw) : ∀ (j c : Nat) (s : Raw), j ≤ c →
    (t.substReply j s).liftReply c = (t.liftReply (c + 1)).substReply j (s.liftReply c) := by
  induction t with
  | reply a n =>
      intro j c s h
      simp only [Raw.liftReply, Raw.substReply]
      repeat' split
      all_goals first
        | omega
        | rfl
        | (simp only [Raw.liftReply, Raw.substReply]; repeat' split) <;>
            first | omega | rfl | (congr 1; omega)
  | fn b ih => intro j c s h; simp [Raw.liftReply, Raw.substReply, ih j c _ h, liftReply_lift]
  | fnPair b ih => intro j c s h; simp [Raw.liftReply, Raw.substReply, ih j c _ h, liftReply_lift]
  | fnOf a b ih =>
      intro j c s h
      simp [Raw.liftReply, Raw.substReply, ih (j + 1) (c + 1) (s.liftReply 0) (by omega),
        liftReply_liftReply s 0 c (by omega)]
  | block f g ihf ihg =>
      intro j c s h
      simp [Raw.liftReply, Raw.substReply, ihf j c s h, ihg j c s h]
  | app f v ihf ihv => intro j c s h; simp [Raw.liftReply, Raw.substReply, ihf j c s h, ihv j c s h]
  | pair u v ihu ihv =>
      intro j c s h
      simp [Raw.liftReply, Raw.substReply, ihu j c s h, ihv j c s h]
  | define v b ihv ihb =>
      intro j c s h
      simp [Raw.liftReply, Raw.substReply, ihv j c _ h, ihb j c _ h, liftReply_lift]
  | _ => intro j c s h; simp [Raw.liftReply, Raw.substReply]

theorem substReply_substReply (t : Raw) : ∀ (k j : Nat) (v s : Raw), k ≤ j →
    (t.substReply k v).substReply j s =
      (t.substReply (j + 1) (s.liftReply k)).substReply k (v.substReply j s) := by
  induction t with
  | reply a n =>
      intro k j v s h
      simp only [Raw.substReply]
      repeat' split
      all_goals first
        | omega
        | rfl
        | (simp only [Raw.substReply, liftReply_substReply_self]; repeat' split) <;>
            first | omega | rfl
  | fn b ih =>
      intro k j v s h
      simp [Raw.substReply, ih k j (v.lift 0) (s.lift 0) h, liftReply_lift, lift_substReply]
  | fnPair b ih =>
      intro k j v s h
      simp [Raw.substReply, ih k j ((v.lift 0).lift 0) ((s.lift 0).lift 0) h, liftReply_lift,
        lift_substReply]
  | fnOf a b ih =>
      intro k j v s h
      simp [Raw.substReply, ih (k + 1) (j + 1) (v.liftReply 0) (s.liftReply 0) (by omega),
        liftReply_liftReply s 0 k (by omega), liftReply_substReply_lo v 0 j s (by omega)]
  | block f g ihf ihg => intro k j v s h; simp [Raw.substReply, ihf k j v s h, ihg k j v s h]
  | app f u ihf ihu => intro k j v s h; simp [Raw.substReply, ihf k j v s h, ihu k j v s h]
  | pair u w ihu ihw => intro k j v s h; simp [Raw.substReply, ihu k j v s h, ihw k j v s h]
  | define u b ihu ihb =>
      intro k j v s h
      simp [Raw.substReply, ihu k j (v.lift 0) (s.lift 0) h, ihb k j (v.lift 0) (s.lift 0) h,
        liftReply_lift, lift_substReply]
  | _ => intro k j v s h; simp [Raw.substReply]

theorem subst_substReply (t : Raw) : ∀ (k j : Nat) (u s : Raw),
    (t.subst k u).substReply j s = (t.substReply j (s.lift k)).subst k (u.substReply j s) := by
  induction t with
  | name n =>
      intro k j u s
      simp only [Raw.subst]
      repeat' split
      all_goals simp [Raw.substReply, Raw.subst, *]
  | reply a n =>
      intro k j u s
      simp only [Raw.substReply]
      repeat' split
      all_goals simp [Raw.substReply, Raw.subst, lift_subst_self]
      all_goals (subst_vars; simp_all) <;> omega
  | fn b ih =>
      intro k j u s
      simp [Raw.subst, Raw.substReply, ih, lift_lift s 0 k (Nat.zero_le _), lift_substReply]
  | fnPair b ih =>
      intro k j u s
      simp [Raw.subst, Raw.substReply, ih, lift_lift s 0 k (Nat.zero_le _),
        lift_lift (s.lift 0) 0 (k + 1) (Nat.zero_le _), lift_substReply]
  | fnOf a b ih =>
      intro k j u s
      simp [Raw.subst, Raw.substReply, ih, liftReply_lift,
        ← liftReply_substReply_lo u 0 j s (Nat.zero_le _)]
  | block f g ihf ihg => intro k j u s; simp [Raw.subst, Raw.substReply, ihf, ihg]
  | app f v ihf ihv => intro k j u s; simp [Raw.subst, Raw.substReply, ihf, ihv]
  | pair p q ihp ihq => intro k j u s; simp [Raw.subst, Raw.substReply, ihp, ihq]
  | define v b ihv ihb =>
      intro k j u s
      simp [Raw.subst, Raw.substReply, ihv, ihb, lift_lift s 0 k (Nat.zero_le _), lift_substReply]
  | _ => intro k j u s; simp [Raw.subst, Raw.substReply]

theorem substReply_subst (t : Raw) : ∀ (k j : Nat) (v s : Raw),
    (t.substReply k v).subst j s = (t.subst j (s.liftReply k)).substReply k (v.subst j s) := by
  induction t with
  | name n =>
      intro k j v s
      simp only [Raw.subst]
      repeat' split
      all_goals simp [Raw.substReply, Raw.subst, liftReply_substReply_self, *]
  | reply a n =>
      intro k j v s
      simp only [Raw.substReply]
      repeat' split
      all_goals simp [Raw.substReply, Raw.subst, *]
  | fn b ih =>
      intro k j v s
      simp [Raw.subst, Raw.substReply, ih, liftReply_lift, lift_subst_lo v 0 j s (Nat.zero_le _)]
  | fnPair b ih =>
      intro k j v s
      simp [Raw.subst, Raw.substReply, ih, liftReply_lift, lift_subst_lo v 0 j s (Nat.zero_le _),
        lift_subst_lo (v.lift 0) 0 (j + 1) (s.lift 0) (Nat.zero_le _)]
  | fnOf a b ih =>
      intro k j v s
      simp [Raw.subst, Raw.substReply, ih, liftReply_liftReply s 0 k (Nat.zero_le _),
        subst_liftReply]
  | block f g ihf ihg => intro k j v s; simp [Raw.subst, Raw.substReply, ihf, ihg]
  | app f u ihf ihu => intro k j v s; simp [Raw.subst, Raw.substReply, ihf, ihu]
  | pair u w ihu ihw => intro k j v s; simp [Raw.subst, Raw.substReply, ihu, ihw]
  | define u b ihu ihb =>
      intro k j v s
      simp [Raw.subst, Raw.substReply, ihu, ihb, liftReply_lift,
        lift_subst_lo v 0 j s (Nat.zero_le _)]
  | _ => intro k j v s; simp [Raw.subst, Raw.substReply]

theorem lift_hold (a : Atom) (b : Raw) (c : Nat) : (b.hold a).lift c = (b.lift (c + 1)).hold a := by
  simp [Raw.hold, lift_subst_hi _ 0 c _ (Nat.zero_le _), liftReply_lift, Raw.lift]

theorem subst_hold (a : Atom) (b : Raw) (j : Nat) (s : Raw) :
    (b.hold a).subst j (s.liftReply 0) = (b.subst (j + 1) (s.lift 0)).hold a := by
  simp only [Raw.hold]
  rw [subst_subst _ 0 j _ _ (Nat.zero_le _), subst_liftReply, liftReply_lift]
  simp [Raw.subst]

theorem liftReply_hold (a : Atom) (b : Raw) (c : Nat) :
    (b.hold a).liftReply (c + 1) = (b.liftReply c).hold a := by
  simp only [Raw.hold]
  rw [subst_liftReply, liftReply_liftReply _ 0 c (Nat.zero_le _)]
  simp [Raw.liftReply]

theorem substReply_hold (a : Atom) (b : Raw) (j : Nat) (s : Raw) :
    (b.hold a).substReply (j + 1) (s.liftReply 0) = (b.substReply j (s.lift 0)).hold a := by
  simp only [Raw.hold]
  rw [subst_substReply, ← liftReply_substReply_lo _ 0 j _ (Nat.zero_le _), liftReply_lift]
  simp [Raw.substReply]

theorem check_lift (h : HostOp) (c : Nat) : h.check.lift c = h.check := by
  cases h <;> simp [HostOp.check, Raw.bytesBody, Raw.byteCheck, Raw.lift]

theorem check_subst (h : HostOp) (j : Nat) (s : Raw) : h.check.subst j s = h.check := by
  cases h <;> simp [HostOp.check, Raw.bytesBody, Raw.byteCheck, Raw.subst]

theorem check_liftReply (h : HostOp) (c : Nat) : h.check.liftReply c = h.check := by
  cases h <;> simp [HostOp.check, Raw.bytesBody, Raw.byteCheck, Raw.liftReply]

theorem check_substReply (h : HostOp) (j : Nat) (s : Raw) : h.check.substReply j s = h.check := by
  cases h <;> simp [HostOp.check, Raw.bytesBody, Raw.byteCheck, Raw.substReply]

theorem lift_guarded (h : HostOp) (b : Raw) (c : Nat) :
    (Raw.guarded h b).lift c = Raw.guarded h (b.lift (c + 1)) := by
  have e := lift_lift b 1 (c + 1) (by omega)
  simp only [Raw.guarded, Raw.lift, check_lift, Nat.zero_add] at e ⊢
  simp [e]

theorem subst_guarded (h : HostOp) (b : Raw) (j : Nat) (s : Raw) :
    (Raw.guarded h b).subst j s = Raw.guarded h (b.subst (j + 1) (s.lift 0)) := by
  simp only [Raw.guarded, Raw.subst]
  rw [lift_subst_lo _ 0 j _ (Nat.zero_le _), check_subst]
  simp [Raw.subst]

theorem liftReply_guarded (h : HostOp) (b : Raw) (c : Nat) :
    (Raw.guarded h b).liftReply c = Raw.guarded h (b.liftReply c) := by
  simp only [Raw.guarded, Raw.liftReply]
  rw [liftReply_lift, check_liftReply]
  simp [Raw.liftReply]

theorem substReply_guarded (h : HostOp) (b : Raw) (j : Nat) (s : Raw) :
    (Raw.guarded h b).substReply j s = Raw.guarded h (b.substReply j (s.lift 0)) := by
  simp only [Raw.guarded, Raw.substReply]
  rw [← lift_substReply, check_substReply]
  simp [Raw.substReply]

end Core
