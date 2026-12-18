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

private theorem Regroups.names {a b} (h : Regroups a b) : a.isNames = b.isNames := by
  induction h <;> simp_all [Raw.isNames, Bool.and_comm, Bool.and_assoc]

private theorem join_after {a b c} (step : Distributes b c) (eqv : Rearranges a c) :
    DistJoin a b := join_steps (.refl _) (.single step) eqv

theorem regroup_distribution {a b c} (g : Regroups a b) (step : Distributes a c) :
    DistJoin c b := by
  induction g generalizing c with
  | sumComm _ _ =>
      obtain ⟨_, d, e⟩ := sum_swap_step step
      exact join_after d e
  | sumAssoc _ _ _ => exact sum_assoc_right_step step
  | sumUnassoc _ _ _ => exact sum_assoc_left_step step
  | productComm _ _ =>
      obtain ⟨_, d, e⟩ := product_swap_step step
      exact join_after d e
  | productAssoc _ _ _ => exact product_assoc_right_step step
  | productUnassoc _ _ _ => exact product_assoc_left_step step
  | meetComm _ _ =>
      obtain ⟨_, d, e⟩ := meet_swap_step step
      exact join_after d e
  | opened l _ ih =>
      cases step with
      | inOpened d => exact (ih d).map (Raw.opened l) Distributes.inOpened (Rearranges.opened l)
  | closed l _ ih =>
      cases step with
      | inClosed d => exact (ih d).map (Raw.closed l) Distributes.inClosed (Rearranges.closed l)
  | sumLeft g ih =>
      cases step with
      | inSumLeft d =>
          exact (ih d).map (Raw.sum · _) Distributes.inSumLeft
            (fun e ↦ (.sum e (.refl _)))
      | inSumRight d => exact join_after (.inSumRight d) (.sum g.rearranges (.refl _))
      | sumZeroRight =>
          exact join_after (.sumZeroRight) g.rearranges
      | sumZeroLeft =>
          cases g
  | sumRight g ih =>
      cases step with
      | inSumRight d =>
          exact (ih d).map (Raw.sum _) Distributes.inSumRight
            (fun e ↦ (.sum (.refl _) e))
      | inSumLeft d => exact join_after (.inSumLeft d) (.sum (.refl _) g.rearranges)
      | sumZeroLeft =>
          exact join_after (.sumZeroLeft) g.rearranges
      | sumZeroRight =>
          cases g
  | productLeft g ih =>
      cases step with
      | inProductLeft d =>
          exact (ih d).map (Raw.product · _) Distributes.inProductLeft
            (fun e ↦ (.product e (.refl _)))
      | inProductRight d => exact join_after (.inProductRight d) (.product g.rearranges (.refl _))
      | productZeroRight =>
          exact join_after (.productZeroRight) (.refl _)
      | productZeroLeft =>
          cases g
      | productOneRight =>
          exact join_after (.productOneRight) g.rearranges
      | productOneLeft =>
          cases g
      | productSumRight =>
          exact join_after (.productSumRight) (.sum (.product g.rearranges (.refl _))
            (.product g.rearranges (.refl _)))
      | productSumLeft =>
          cases g with
          | sumComm _ _ => exact join_after (.productSumLeft) (.sumComm _ _)
          | sumLeft r =>
              exact join_after (.productSumLeft) (.sum (.product r.rearranges (.refl _)) (.refl _))
          | sumRight r =>
              exact join_after (.productSumLeft) (.sum (.refl _) (.product r.rearranges (.refl _)))
          | sumAssoc _ _ _ =>
              exact join_steps (.single (.inSumRight (.productSumLeft)))
                (.step (.productSumLeft) (.single (.inSumLeft (.productSumLeft)))) (.sumAssoc _ _ _)
          | sumUnassoc _ _ _ =>
              exact join_steps (.single (.inSumLeft (.productSumLeft)))
                (.step (.productSumLeft) (.single (.inSumRight (.productSumLeft)))) (.symm
                  (.sumAssoc _ _ _))
  | productRight g ih =>
      cases step with
      | inProductRight d =>
          exact (ih d).map (Raw.product _) Distributes.inProductRight
            (fun e ↦ (.product (.refl _) e))
      | inProductLeft d => exact join_after (.inProductLeft d) (.product (.refl _) g.rearranges)
      | productZeroLeft =>
          exact join_after (.productZeroLeft) (.refl _)
      | productZeroRight =>
          cases g
      | productOneLeft =>
          exact join_after (.productOneLeft) g.rearranges
      | productOneRight =>
          cases g
      | productSumLeft =>
          exact join_after (.productSumLeft) (.sum (.product (.refl _) g.rearranges) (.product
            (.refl _) g.rearranges))
      | productSumRight =>
          cases g with
          | sumComm _ _ => exact join_after (.productSumRight) (.sumComm _ _)
          | sumLeft r =>
              exact join_after (.productSumRight) (.sum (.product (.refl _) r.rearranges) (.refl _))
          | sumRight r =>
              exact join_after (.productSumRight) (.sum (.refl _) (.product (.refl _) r.rearranges))
          | sumAssoc _ _ _ =>
              exact join_steps (.single (.inSumRight (.productSumRight)))
                (.step (.productSumRight) (.single (.inSumLeft (.productSumRight))))
                  (.sumAssoc _ _ _)
          | sumUnassoc _ _ _ =>
              exact join_steps (.single (.inSumLeft (.productSumRight)))
                (.step (.productSumRight) (.single (.inSumRight (.productSumRight)))) (.symm
                  (.sumAssoc _ _ _))
  | meetLeft g ih =>
      cases step with
      | inMeetLeft d =>
          exact (ih d).map (Raw.meet · _) Distributes.inMeetLeft
            (fun e ↦ (.meet e (.refl _)))
      | inMeetRight d => exact join_after (.inMeetRight d) (.meet g.rearranges (.refl _))
      | meetZeroRight =>
          exact join_after (.meetZeroRight) (.refl _)
      | meetZeroLeft =>
          cases g
      | meetOneRight h =>
          exact join_after (.meetOneRight (g.names ▸ h)) (.refl _)
      | meetOneLeft h =>
          cases g
      | meetSumRight =>
          exact join_after (.meetSumRight) (.sum (.meet g.rearranges (.refl _))
            (.meet g.rearranges (.refl _)))
      | meetSumLeft =>
          cases g with
          | sumComm _ _ => exact join_after (.meetSumLeft) (.sumComm _ _)
          | sumLeft r =>
              exact join_after (.meetSumLeft) (.sum (.meet r.rearranges (.refl _)) (.refl _))
          | sumRight r =>
              exact join_after (.meetSumLeft) (.sum (.refl _) (.meet r.rearranges (.refl _)))
          | sumAssoc _ _ _ =>
              exact join_steps (.single (.inSumRight (.meetSumLeft)))
                (.step (.meetSumLeft) (.single (.inSumLeft (.meetSumLeft)))) (.sumAssoc _ _ _)
          | sumUnassoc _ _ _ =>
              exact join_steps (.single (.inSumLeft (.meetSumLeft)))
                (.step (.meetSumLeft) (.single (.inSumRight (.meetSumLeft)))) (.symm
                  (.sumAssoc _ _ _))
      | meetProductRight h =>
          exact join_after (.meetProductRight (g.names ▸ h)) (.product (.meet g.rearranges
            (.refl _)) (.meet g.rearranges (.refl _)))
      | meetProductLeft h =>
          cases g with
          | productComm _ _ => exact join_after (.meetProductLeft h) (.productComm _ _)
          | productLeft r =>
              exact join_after (.meetProductLeft h) (.product (.meet r.rearranges (.refl _))
                (.refl _))
          | productRight r =>
              exact join_after (.meetProductLeft h) (.product (.refl _) (.meet r.rearranges
                (.refl _)))
          | productAssoc _ _ _ =>
              exact join_steps (.single (.inProductRight (.meetProductLeft h)))
                (.step (.meetProductLeft h) (.single (.inProductLeft (.meetProductLeft h))))
                  (.productAssoc _ _ _)
          | productUnassoc _ _ _ =>
              exact join_steps (.single (.inProductLeft (.meetProductLeft h)))
                (.step (.meetProductLeft h) (.single (.inProductRight (.meetProductLeft h))))
                  (.symm (.productAssoc _ _ _))
      | miss h => cases g; exact join_after (.miss h) (.refl _)
      | missExchanged h => cases g; exact join_after (.missExchanged h) (.refl _)
      | openedOnOpened => cases g; exact join_after (.openedOnOpened) (.refl _)
      | closedOnClosed => cases g; exact join_after (.closedOnClosed) (.refl _)
  | meetRight g ih =>
      cases step with
      | inMeetRight d =>
          exact (ih d).map (Raw.meet _) Distributes.inMeetRight
            (fun e ↦ (.meet (.refl _) e))
      | inMeetLeft d => exact join_after (.inMeetLeft d) (.meet (.refl _) g.rearranges)
      | meetZeroLeft =>
          exact join_after (.meetZeroLeft) (.refl _)
      | meetZeroRight =>
          cases g
      | meetOneLeft h =>
          exact join_after (.meetOneLeft (g.names ▸ h)) (.refl _)
      | meetOneRight h =>
          cases g
      | meetSumLeft =>
          exact join_after (.meetSumLeft) (.sum (.meet (.refl _) g.rearranges) (.meet
            (.refl _) g.rearranges))
      | meetSumRight =>
          cases g with
          | sumComm _ _ => exact join_after (.meetSumRight) (.sumComm _ _)
          | sumLeft r =>
              exact join_after (.meetSumRight) (.sum (.meet (.refl _) r.rearranges) (.refl _))
          | sumRight r =>
              exact join_after (.meetSumRight) (.sum (.refl _) (.meet (.refl _) r.rearranges))
          | sumAssoc _ _ _ =>
              exact join_steps (.single (.inSumRight (.meetSumRight)))
                (.step (.meetSumRight) (.single (.inSumLeft (.meetSumRight)))) (.sumAssoc _ _ _)
          | sumUnassoc _ _ _ =>
              exact join_steps (.single (.inSumLeft (.meetSumRight)))
                (.step (.meetSumRight) (.single (.inSumRight (.meetSumRight)))) (.symm
                  (.sumAssoc _ _ _))
      | meetProductLeft h =>
          exact join_after (.meetProductLeft (g.names ▸ h)) (.product (.meet
            (.refl _) g.rearranges) (.meet (.refl _) g.rearranges))
      | meetProductRight h =>
          cases g with
          | productComm _ _ => exact join_after (.meetProductRight h) (.productComm _ _)
          | productLeft r =>
              exact join_after (.meetProductRight h) (.product (.meet (.refl _) r.rearranges)
                (.refl _))
          | productRight r =>
              exact join_after (.meetProductRight h) (.product (.refl _) (.meet
                (.refl _) r.rearranges))
          | productAssoc _ _ _ =>
              exact join_steps (.single (.inProductRight (.meetProductRight h)))
                (.step (.meetProductRight h) (.single (.inProductLeft (.meetProductRight h))))
                  (.productAssoc _ _ _)
          | productUnassoc _ _ _ =>
              exact join_steps (.single (.inProductLeft (.meetProductRight h)))
                (.step (.meetProductRight h) (.single (.inProductRight (.meetProductRight h))))
                  (.symm (.productAssoc _ _ _))
      | miss h => cases g; exact join_after (.miss h) (.refl _)
      | missExchanged h => cases g; exact join_after (.missExchanged h) (.refl _)
      | openedOnOpened => cases g; exact join_after (.openedOnOpened) (.refl _)
      | closedOnClosed => cases g; exact join_after (.closedOnClosed) (.refl _)

theorem distribution_confluence {a b u v} (eqv : Rearranges a b)
    (au : Steps Distributes a u) (bv : Steps Distributes b v) : DistJoin u v :=
  distribution_confluence_of_coherence regroup_distribution eqv au bv

end Core
