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

private theorem names_lift (t : Raw) (j : Nat) (h : t.isNames = true) :
    (t.lift j).isNames = true := by
  induction t generalizing j with
  | product a b ha hb =>
      simp only [Raw.isNames, Bool.and_eq_true] at h
      simp [Raw.lift, Raw.isNames, ha _ h.1, hb _ h.2]
  | name => simp [Raw.isNames] at h
  | _ => exact h

theorem Red.under_lift {a b : Raw} (r : Red a b) (j : Nat) :
    Red (a.lift j) (b.lift j) := by
  induction r generalizing j with
  | close =>
      simp only [Raw.lift, Raw.held, lift_subst_hi _ 0 j _ (Nat.zero_le _)]
      exact .close
  | closeExchanged =>
      simp only [Raw.lift, Raw.held, lift_subst_hi _ 0 j _ (Nat.zero_le _)]
      exact .closeExchanged
  | miss h => exact .miss h
  | missExchanged h => exact .missExchanged h
  | openedOnOpened => exact .openedOnOpened
  | closedOnClosed => exact .closedOnClosed
  | meetZeroLeft => exact .meetZeroLeft
  | meetZeroRight => exact .meetZeroRight
  | meetSumLeft => exact .meetSumLeft
  | meetSumRight => exact .meetSumRight
  | meetOneLeft h => exact .meetOneLeft (names_lift _ j h)
  | meetOneRight h => exact .meetOneRight (names_lift _ j h)
  | meetProductLeft h => exact .meetProductLeft (names_lift _ j h)
  | meetProductRight h => exact .meetProductRight (names_lift _ j h)
  | sumZeroLeft => exact .sumZeroLeft
  | sumZeroRight => exact .sumZeroRight
  | productZeroLeft => exact .productZeroLeft
  | productZeroRight => exact .productZeroRight
  | productOneLeft => exact .productOneLeft
  | productOneRight => exact .productOneRight
  | productSumLeft => exact .productSumLeft
  | productSumRight => exact .productSumRight
  | inClosed _ ih => exact .inClosed (ih _)
  | inOpened _ ih => exact .inOpened (ih _)
  | inSumLeft _ ih => exact .inSumLeft (ih _)
  | inSumRight _ ih => exact .inSumRight (ih _)
  | inProductLeft _ ih => exact .inProductLeft (ih _)
  | inProductRight _ ih => exact .inProductRight (ih _)
  | inMeetLeft _ ih => exact .inMeetLeft (ih _)
  | inMeetRight _ ih => exact .inMeetRight (ih _)

private theorem names_subst (t : Raw) (j : Nat) (s : Raw) (h : t.isNames = true) :
    (t.subst j s).isNames = true := by
  induction t generalizing j with
  | product a b ha hb =>
      simp only [Raw.isNames, Bool.and_eq_true] at h
      simp [Raw.subst, Raw.isNames, ha _ h.1, hb _ h.2]
  | name => simp [Raw.isNames] at h
  | _ => exact h

theorem Red.under_subst {a b : Raw} (r : Red a b) (j : Nat) (s : Raw) :
    Red (a.subst j s) (b.subst j s) := by
  induction r generalizing j s with
  | close =>
      simp only [Raw.subst, Raw.held, subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .close
  | closeExchanged =>
      simp only [Raw.subst, Raw.held, subst_subst _ 0 j _ _ (Nat.zero_le _)]
      exact .closeExchanged
  | miss h => exact .miss h
  | missExchanged h => exact .missExchanged h
  | openedOnOpened => exact .openedOnOpened
  | closedOnClosed => exact .closedOnClosed
  | meetZeroLeft => exact .meetZeroLeft
  | meetZeroRight => exact .meetZeroRight
  | meetSumLeft => exact .meetSumLeft
  | meetSumRight => exact .meetSumRight
  | meetOneLeft h => exact .meetOneLeft (names_subst _ j s h)
  | meetOneRight h => exact .meetOneRight (names_subst _ j s h)
  | meetProductLeft h => exact .meetProductLeft (names_subst _ j s h)
  | meetProductRight h => exact .meetProductRight (names_subst _ j s h)
  | sumZeroLeft => exact .sumZeroLeft
  | sumZeroRight => exact .sumZeroRight
  | productZeroLeft => exact .productZeroLeft
  | productZeroRight => exact .productZeroRight
  | productOneLeft => exact .productOneLeft
  | productOneRight => exact .productOneRight
  | productSumLeft => exact .productSumLeft
  | productSumRight => exact .productSumRight
  | inClosed _ ih => exact .inClosed (ih _ _)
  | inOpened _ ih => exact .inOpened (ih _ _)
  | inSumLeft _ ih => exact .inSumLeft (ih _ _)
  | inSumRight _ ih => exact .inSumRight (ih _ _)
  | inProductLeft _ ih => exact .inProductLeft (ih _ _)
  | inProductRight _ ih => exact .inProductRight (ih _ _)
  | inMeetLeft _ ih => exact .inMeetLeft (ih _ _)
  | inMeetRight _ ih => exact .inMeetRight (ih _ _)


theorem Reds.subst_value (body : Raw) {a b : Raw} (steps : Reds a b) (j : Nat) :
    Reds (body.subst j a) (body.subst j b) := by
  induction body generalizing j a b with
  | name n =>
      simp only [Raw.subst]
      split
      · exact steps
      · exact .refl _
  | closed label _ ih =>
      exact Reds.map (Raw.closed label) Red.inClosed
        (ih (Reds.map (Raw.lift 0) (fun r ↦ r.under_lift 0) steps) (j + 1))
  | opened label _ ih =>
      exact Reds.map (Raw.opened label) Red.inOpened
        (ih (Reds.map (Raw.lift 0) (fun r ↦ r.under_lift 0) steps) (j + 1))
  | sum _ _ hl hr => exact Reds.sum (hl steps j) (hr steps j)
  | product _ _ hl hr => exact Reds.product (hl steps j) (hr steps j)
  | meet _ _ hl hr => exact Reds.meet (hl steps j) (hr steps j)
  | zero => exact .refl _
  | one => exact .refl _

theorem Reds.substitute {a b u v : Raw} (body : Reds a b) (value : Reds u v) (j : Nat) :
    Reds (a.subst j u) (b.subst j v) :=
  (Reds.map (fun t ↦ t.subst j u) (fun r ↦ r.under_subst j u) body).trans
    (value.subst_value b j)

theorem matching_meeting_joins (label : String) {f g a b : Raw}
    (body : Reds f g) (payload : Reds a b) :
    ∃ result, Reds (f.subst 0 (Raw.held label a)) result ∧
      Reds (Raw.carried label g b) result :=
  ⟨_, body.substitute (payload.substitute (Reds.map (Raw.closed label) Red.inClosed payload) 0) 0,
    carried_reds label g b⟩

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

inductive Parallel : Raw → Raw → Prop where
  | refl (t : Raw) : Parallel t t
  | step {a b} : Red a b → Parallel a b
  | opened (label : String) {a b} : Parallel a b → Parallel (.opened label a) (.opened label b)
  | closed (label : String) {a b} : Parallel a b → Parallel (.closed label a) (.closed label b)
  | sum {a b c d} : Parallel a b → Parallel c d → Parallel (.sum a c) (.sum b d)
  | product {a b c d} : Parallel a b → Parallel c d → Parallel (.product a c) (.product b d)
  | meet {a b c d} : Parallel a b → Parallel c d → Parallel (.meet a c) (.meet b d)
  | matching (label : String) {f g a b} : Parallel f g → Parallel a b →
      Parallel (Raw.carried label f a) (g.subst 0 (Raw.held label b))

theorem Parallel.reds {a b : Raw} (h : Parallel a b) : Reds a b := by
  induction h with
  | refl => exact .refl _
  | step h => exact .single h
  | opened label _ ih => exact Reds.map (Raw.opened label) Red.inOpened ih
  | closed label _ ih => exact Reds.map (Raw.closed label) Red.inClosed ih
  | sum _ _ hl hr => exact Reds.sum hl hr
  | product _ _ hl hr => exact Reds.product hl hr
  | meet _ _ hl hr => exact Reds.meet hl hr
  | matching label _ _ hf ha =>
      exact (Reds.meet (Reds.map (Raw.opened label) Red.inOpened hf)
        (Reds.map (Raw.closed label) Red.inClosed ha)).trans (carried_reds _ _ _)

theorem Parallel.copy_across_product {a b c d : Raw} (ab : Parallel a b) (cd : Parallel c d)
    {u v : Raw} (uv : Parallel u v) :
    Parallel (.sum (.product a u) (.product c u)) (.sum (.product b v) (.product d v)) :=
  .sum (.product ab uv) (.product cd uv)

theorem Parallel.copy_across_meeting {a b c d : Raw} (ab : Parallel a b) (cd : Parallel c d)
    {u v : Raw} (uv : Parallel u v) :
    Parallel (.sum (.meet a u) (.meet c u)) (.sum (.meet b v) (.meet d v)) :=
  .sum (.meet ab uv) (.meet cd uv)

theorem red_not_confluent : ¬ ConfluentUpTo Eq := by
  intro confluent
  obtain ⟨a, b, ha, hb, e⟩ := confluent groups_of_two groups_of_three
  have four := sum_normal copies_two_normal copies_two_normal (by decide) (by decide)
  have left := normal_stays ha (sum_normal copies_two_normal four (by decide) (by decide))
  have right := normal_stays hb
    (sum_normal copies_three_normal copies_three_normal (by decide) (by decide))
  rw [left, right] at e
  cases e

private theorem rearranges_zero {a b : Raw} (h : Rearranges a b) :
    a = .zero ↔ b = .zero := by
  induction h <;> simp_all

theorem rearrangement_can_require_extra_steps :
    ∃ a b, Rearranges a b ∧ Red a .zero ∧
      (∀ c, Red b c → ¬ Rearranges c .zero) ∧ Reds b .zero := by
  let tag := Raw.closed "tag" .one
  refine ⟨.product .zero (.product tag tag), .product (.product .zero tag) tag,
    .productAssoc _ _ _, .productZeroLeft, ?_,
    .step (.inProductLeft .productZeroLeft) (.single .productZeroLeft)⟩
  intro c step rearrangement
  obtain rfl := (rearranges_zero rearrangement).mpr rfl
  dsimp [tag] at step
  cases step

private theorem parallel_zero {t : Raw} (h : Parallel .zero t) : t = .zero := by
  cases h with
  | refl => rfl
  | step h => cases h

theorem parallel_distribution_needs_multiple_rounds :
    ∃ t b, Parallel t .zero ∧ Parallel t b ∧
      (¬ ∃ l r, Parallel .zero l ∧ Parallel b r ∧ Rearranges l r) ∧ Reds b .zero := by
  let item := Raw.product .zero .one
  refine ⟨.product .zero (.sum .one .one), .sum item item,
    .step .productZeroLeft, .step .productSumRight, ?_, ?_⟩
  · rintro ⟨l, r, hl, hr, eqv⟩
    obtain rfl := parallel_zero hl
    obtain rfl := (rearranges_zero eqv).mp rfl
    dsimp [item] at hr
    cases hr with
    | step h => cases h
  · exact (Reds.sum (.single Red.productZeroLeft) (.single Red.productZeroLeft)).trans
      (.single .sumZeroLeft)

theorem red_has_cycle : ∃ t, Red t t := by
  let identity := Raw.opened "x" (.name 0)
  let content := Raw.meet identity (.name 0)
  exact ⟨.meet identity (.closed "x" content), Red.close⟩

theorem red_not_terminating : ¬ WellFounded (fun (u t : Raw) ↦ Red t u) := by
  intro wf
  obtain ⟨t, loop⟩ := red_has_cycle
  have impossible : ∀ a : Raw, Red a a → False := by
    intro a
    induction a using wf.induction with
    | h a ih => exact fun step ↦ ih a step step
  exact impossible t loop

end Core
