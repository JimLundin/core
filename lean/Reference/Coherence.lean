import Reference.Normal

namespace Core

theorem sum_swap_step {a b u} (h : Distributes (.sum a b) u) :
    ∃ v, Distributes (.sum b a) v ∧ Rearranges u v := by
  cases h with
  | inSumLeft h => exact ⟨_, .inSumRight h, .sumComm _ _⟩
  | sumZeroLeft => exact ⟨_, .sumZeroRight, .refl _⟩
  | inSumRight h => exact ⟨_, .inSumLeft h, .sumComm _ _⟩
  | sumZeroRight => exact ⟨_, .sumZeroLeft, .refl _⟩

theorem product_swap_step {a b u} (h : Distributes (.product a b) u) :
    ∃ v, Distributes (.product b a) v ∧ Rearranges u v := by
  cases h with
  | inProductLeft h => exact ⟨_, .inProductRight h, .productComm _ _⟩
  | productZeroLeft => exact ⟨_, .productZeroRight, .refl _⟩
  | productOneLeft => exact ⟨_, .productOneRight, .refl _⟩
  | productSumLeft => exact ⟨_, .productSumRight, .sum (.productComm _ _) (.productComm _ _)⟩
  | inProductRight h => exact ⟨_, .inProductLeft h, .productComm _ _⟩
  | productZeroRight => exact ⟨_, .productZeroLeft, .refl _⟩
  | productOneRight => exact ⟨_, .productOneLeft, .refl _⟩
  | productSumRight => exact ⟨_, .productSumLeft, .sum (.productComm _ _) (.productComm _ _)⟩

theorem meet_swap_step {a b u} (h : Distributes (.meet a b) u) :
    ∃ v, Distributes (.meet b a) v ∧ Rearranges u v := by
  cases h with
  | inMeetLeft h => exact ⟨_, .inMeetRight h, .meetComm _ _⟩
  | meetZeroLeft => exact ⟨_, .meetZeroRight, .refl _⟩
  | meetOneLeft h => exact ⟨_, .meetOneRight h, .refl _⟩
  | meetSumLeft => exact ⟨_, .meetSumRight, .sum (.meetComm _ _) (.meetComm _ _)⟩
  | meetProductLeft h => exact ⟨_, .meetProductRight h, .product (.meetComm _ _) (.meetComm _ _)⟩
  | inMeetRight h => exact ⟨_, .inMeetLeft h, .meetComm _ _⟩
  | meetZeroRight => exact ⟨_, .meetZeroLeft, .refl _⟩
  | meetOneRight h => exact ⟨_, .meetOneLeft h, .refl _⟩
  | meetSumRight => exact ⟨_, .meetSumLeft, .sum (.meetComm _ _) (.meetComm _ _)⟩
  | meetProductRight h => exact ⟨_, .meetProductLeft h, .product (.meetComm _ _) (.meetComm _ _)⟩
  | miss h => exact ⟨_, .missExchanged h, .refl _⟩
  | missExchanged h => exact ⟨_, .miss h, .refl _⟩
  | openedOnOpened => exact ⟨_, .openedOnOpened, .refl _⟩
  | closedOnClosed => exact ⟨_, .closedOnClosed, .refl _⟩

private theorem join_steps {a b c d} (l : Steps Distributes a c) (r : Steps Distributes b d)
    (e : Rearranges c d) : DistJoin a b := ⟨_, _, l, r, e⟩

theorem sum_assoc_right_step {a b c u} (h : Distributes (.sum a (.sum b c)) u) :
    DistJoin u (.sum (.sum a b) c) := by
  cases h with
  | inSumLeft h =>
      exact join_steps (.refl _) (.single (.inSumLeft (.inSumLeft h))) (.sumAssoc _ _ _)
  | inSumRight h =>
      cases h with
      | inSumLeft h =>
          exact join_steps (.refl _) (.single (.inSumLeft (.inSumRight h))) (.sumAssoc _ _ _)
      | inSumRight h => exact join_steps (.refl _) (.single (.inSumRight h)) (.sumAssoc _ _ _)
      | sumZeroLeft => exact join_steps (.refl _) (.single (.inSumLeft .sumZeroRight)) (.refl _)
      | sumZeroRight => exact join_steps (.refl _) (.single .sumZeroRight) (.refl _)
  | sumZeroLeft => exact join_steps (.refl _) (.single (.inSumLeft .sumZeroLeft)) (.refl _)

theorem sum_assoc_left_step {a b c u} (h : Distributes (.sum (.sum a b) c) u) :
    DistJoin u (.sum a (.sum b c)) := by
  cases h with
  | inSumRight h =>
      exact join_steps (.refl _) (.single (.inSumRight (.inSumRight h))) (.symm (.sumAssoc _ _ _))
  | inSumLeft h =>
      cases h with
      | inSumLeft h => exact join_steps (.refl _) (.single (.inSumLeft h)) (.symm (.sumAssoc _ _ _))
      | inSumRight h =>
          exact join_steps (.refl _) (.single (.inSumRight (.inSumLeft h))) (.symm
            (.sumAssoc _ _ _))
      | sumZeroLeft => exact join_steps (.refl _) (.single .sumZeroLeft) (.refl _)
      | sumZeroRight => exact join_steps (.refl _) (.single (.inSumRight .sumZeroLeft)) (.refl _)
  | sumZeroRight => exact join_steps (.refl _) (.single (.inSumRight .sumZeroRight)) (.refl _)

theorem product_assoc_right_step {a b c u} (h : Distributes (.product a (.product b c)) u) :
    DistJoin u (.product (.product a b) c) := by
  cases h with
  | inProductLeft h =>
      exact join_steps (.refl _) (.single (.inProductLeft (.inProductLeft h))) (.productAssoc _ _ _)
  | inProductRight h =>
      cases h with
      | inProductLeft h =>
          exact join_steps (.refl _) (.single (.inProductLeft (.inProductRight h)))
            (.productAssoc _ _ _)
      | inProductRight h =>
          exact join_steps (.refl _) (.single (.inProductRight h)) (.productAssoc _ _ _)
      | productZeroLeft =>
          exact join_steps (.single .productZeroRight) (.step (.inProductLeft .productZeroRight)
            (.single .productZeroLeft)) (.refl _)
      | productZeroRight =>
          exact join_steps (.single .productZeroRight) (.single .productZeroRight) (.refl _)
      | productOneLeft =>
          exact join_steps (.refl _) (.single (.inProductLeft .productOneRight)) (.refl _)
      | productOneRight => exact join_steps (.refl _) (.single .productOneRight) (.refl _)
      | productSumLeft =>
          exact join_steps (.single .productSumRight) (.step (.inProductLeft .productSumRight)
            (.single .productSumLeft))
            (.sum (.productAssoc _ _ _) (.productAssoc _ _ _))
      | productSumRight =>
          exact join_steps (.single .productSumRight) (.single .productSumRight)
            (.sum (.productAssoc _ _ _) (.productAssoc _ _ _))
  | productZeroLeft =>
      exact join_steps (.refl _) (.step (.inProductLeft .productZeroLeft)
        (.single .productZeroLeft)) (.refl _)
  | productOneLeft =>
      exact join_steps (.refl _) (.single (.inProductLeft .productOneLeft)) (.refl _)
  | productSumLeft =>
      exact join_steps (.refl _) (.step (.inProductLeft .productSumLeft)
        (.single .productSumLeft)) (.sum (.productAssoc _ _ _) (.productAssoc _ _ _))

theorem product_assoc_left_step {a b c u} (h : Distributes (.product (.product a b) c) u) :
    DistJoin u (.product a (.product b c)) := by
  cases h with
  | inProductRight h =>
      exact join_steps (.refl _) (.single (.inProductRight (.inProductRight h))) (.symm
        (.productAssoc _ _ _))
  | inProductLeft h =>
      cases h with
      | inProductLeft h =>
          exact join_steps (.refl _) (.single (.inProductLeft h)) (.symm (.productAssoc _ _ _))
      | inProductRight h =>
          exact join_steps (.refl _) (.single (.inProductRight (.inProductLeft h))) (.symm
            (.productAssoc _ _ _))
      | productZeroLeft =>
          exact join_steps (.single .productZeroLeft) (.single .productZeroLeft) (.refl _)
      | productZeroRight =>
          exact join_steps (.single .productZeroLeft) (.step (.inProductRight .productZeroLeft)
            (.single .productZeroRight)) (.refl _)
      | productOneLeft => exact join_steps (.refl _) (.single .productOneLeft) (.refl _)
      | productOneRight =>
          exact join_steps (.refl _) (.single (.inProductRight .productOneLeft)) (.refl _)
      | productSumLeft =>
          exact join_steps (.single .productSumLeft) (.single .productSumLeft)
            (.sum (.symm (.productAssoc _ _ _)) (.symm (.productAssoc _ _ _)))
      | productSumRight =>
          exact join_steps (.single .productSumLeft) (.step (.inProductRight .productSumLeft)
            (.single .productSumRight))
            (.sum (.symm (.productAssoc _ _ _)) (.symm (.productAssoc _ _ _)))
  | productZeroRight =>
      exact join_steps (.refl _) (.step (.inProductRight .productZeroRight)
        (.single .productZeroRight)) (.refl _)
  | productOneRight =>
      exact join_steps (.refl _) (.single (.inProductRight .productOneRight)) (.refl _)
  | productSumRight =>
      exact join_steps (.refl _) (.step (.inProductRight .productSumRight)
        (.single .productSumRight)) (.sum (.symm (.productAssoc _ _ _)) (.symm
          (.productAssoc _ _ _)))

end Core
