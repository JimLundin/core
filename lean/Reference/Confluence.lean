import Reference.Rules

namespace Core

inductive Rearranges : Raw → Raw → Prop where
  | refl (a : Raw) : Rearranges a a
  | symm {a b} : Rearranges a b → Rearranges b a
  | trans {a b c} : Rearranges a b → Rearranges b c → Rearranges a c
  | opened (label : String) {a b} : Rearranges a b → Rearranges (.opened label a) (.opened label b)
  | closed (label : String) {a b} : Rearranges a b → Rearranges (.closed label a) (.closed label b)
  | sum {a b c d} : Rearranges a b → Rearranges c d → Rearranges (.sum a c) (.sum b d)
  | product {a b c d} :
      Rearranges a b → Rearranges c d → Rearranges (.product a c) (.product b d)
  | meet {a b c d} : Rearranges a b → Rearranges c d → Rearranges (.meet a c) (.meet b d)
  | sumComm (a b) : Rearranges (.sum a b) (.sum b a)
  | sumAssoc (a b c) : Rearranges (.sum a (.sum b c)) (.sum (.sum a b) c)
  | productComm (a b) : Rearranges (.product a b) (.product b a)
  | productAssoc (a b c) : Rearranges (.product a (.product b c)) (.product (.product a b) c)
  | meetComm (a b) : Rearranges (.meet a b) (.meet b a)

def ConfluentUpTo (equiv : Raw → Raw → Prop) : Prop :=
  ∀ {t a b}, Reds t a → Reds t b → ∃ c d, Reds a c ∧ Reds b d ∧ equiv c d

private theorem sum_normal {a b : Raw} (ha : ∀ t, ¬ Red a t) (hb : ∀ t, ¬ Red b t)
    (az : a ≠ .zero) (bz : b ≠ .zero) : ∀ t, ¬ Red (.sum a b) t := by
  intro t step
  cases step with
  | sumZeroLeft => exact az rfl
  | sumZeroRight => exact bz rfl
  | inSumLeft h => exact ha _ h
  | inSumRight h => exact hb _ h

private theorem normal_stays {a b : Raw} (h : Reds a b) (normal : ∀ t, ¬ Red a t) : b = a := by
  cases h with
  | refl => rfl
  | step first _ => exact False.elim (normal _ first)

private def two : Raw := .sum .one .one

private def three : Raw := .sum .one two

private theorem copies_normal : ∀ t, ¬ Red .one t := by
  intro t h
  cases h

private theorem copies_two_normal : ∀ t, ¬ Red two t :=
  sum_normal copies_normal copies_normal (by decide) (by decide)

private theorem copies_three_normal : ∀ t, ¬ Red three t :=
  sum_normal copies_normal copies_two_normal (by decide) (by decide)

private theorem groups_of_two : Reds (.product three two) (.sum two (.sum two two)) := by
  apply Reds.step Red.productSumLeft
  apply Reds.sum (Reds.single Red.productOneLeft)
  exact .step .productSumLeft (Reds.sum (.single .productOneLeft) (.single .productOneLeft))

private theorem groups_of_three : Reds (.product three two) (.sum three three) := by
  exact .step .productSumRight (Reds.sum (.single .productOneRight) (.single .productOneRight))

theorem sum_interchange (a b c d : Raw) :
    Rearranges (.sum (.sum a b) (.sum c d)) (.sum (.sum a c) (.sum b d)) := by
  apply Rearranges.trans (.symm (.sumAssoc _ _ _))
  apply Rearranges.trans (.sum (.refl _) (.sumAssoc _ _ _))
  apply Rearranges.trans (.sum (.refl _) (.sum (.sumComm _ _) (.refl _)))
  apply Rearranges.trans (.sum (.refl _) (.symm (.sumAssoc _ _ _)))
  exact .sumAssoc _ _ _

theorem product_of_sums_joins (a b c d : Raw) :
    ∃ l r, Reds (.sum (.product a (.sum c d)) (.product b (.sum c d))) l ∧
      Reds (.sum (.product (.sum a b) c) (.product (.sum a b) d)) r ∧ Rearranges l r :=
  ⟨_, _, Reds.sum (.single .productSumRight) (.single .productSumRight),
    Reds.sum (.single .productSumLeft) (.single .productSumLeft), sum_interchange _ _ _ _⟩

theorem meeting_of_sums_joins (a b c d : Raw) :
    ∃ l r, Reds (.sum (.meet a (.sum c d)) (.meet b (.sum c d))) l ∧
      Reds (.sum (.meet (.sum a b) c) (.meet (.sum a b) d)) r ∧ Rearranges l r :=
  ⟨_, _, Reds.sum (.single .meetSumRight) (.single .meetSumRight),
    Reds.sum (.single .meetSumLeft) (.single .meetSumLeft), sum_interchange _ _ _ _⟩

theorem red_not_confluent : ¬ ConfluentUpTo Eq := by
  intro confluent
  obtain ⟨a, b, ha, hb, e⟩ := confluent groups_of_two groups_of_three
  have four := sum_normal copies_two_normal copies_two_normal (by decide) (by decide)
  have left := normal_stays ha (sum_normal copies_two_normal four (by decide) (by decide))
  have right := normal_stays hb
    (sum_normal copies_three_normal copies_three_normal (by decide) (by decide))
  rw [left, right] at e
  cases e

end Core
