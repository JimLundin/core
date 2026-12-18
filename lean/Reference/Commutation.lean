import Reference.Matching

namespace Core

theorem Distributes.under_lift {a b : Raw} (r : Distributes a b) (j : Nat) :
    Distributes (a.lift j) (b.lift j) := by
  induction r generalizing j with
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

theorem Distributes.under_subst {a b : Raw} (r : Distributes a b) (j : Nat) (s : Raw) :
    Distributes (a.subst j s) (b.subst j s) := by
  induction r generalizing j s with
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

private theorem dist_sum {a b c d} (ab : Steps Distributes a b) (cd : Steps Distributes c d) :
    Steps Distributes (.sum a c) (.sum b d) :=
  (ab.map (Raw.sum · _) Distributes.inSumLeft).trans
    (cd.map (Raw.sum _) Distributes.inSumRight)

private theorem dist_product {a b c d} (ab : Steps Distributes a b) (cd : Steps Distributes c d) :
    Steps Distributes (.product a c) (.product b d) :=
  (ab.map (Raw.product · _) Distributes.inProductLeft).trans
    (cd.map (Raw.product _) Distributes.inProductRight)

private theorem dist_meet {a b c d} (ab : Steps Distributes a b) (cd : Steps Distributes c d) :
    Steps Distributes (.meet a c) (.meet b d) :=
  (ab.map (Raw.meet · _) Distributes.inMeetLeft).trans
    (cd.map (Raw.meet _) Distributes.inMeetRight)

private theorem dist_value (f : Raw) {a b} (ab : Steps Distributes a b) (j : Nat) :
    Steps Distributes (f.subst j a) (f.subst j b) := by
  induction f generalizing a b j with
  | name n =>
      simp only [Raw.subst]
      split <;> first | exact ab | exact .refl _
  | opened l _ ih =>
      exact (ih (ab.map (Raw.lift 0) (fun h ↦ h.under_lift 0)) (j + 1)).map
        (Raw.opened l) Distributes.inOpened
  | closed l _ ih =>
      exact (ih (ab.map (Raw.lift 0) (fun h ↦ h.under_lift 0)) (j + 1)).map
        (Raw.closed l) Distributes.inClosed
  | sum _ _ hl hr => exact dist_sum (hl ab j) (hr ab j)
  | meet _ _ hl hr => exact dist_meet (hl ab j) (hr ab j)
  | product _ _ hl hr => exact dist_product (hl ab j) (hr ab j)
  | _ => exact .refl _

private theorem dist_result {f g a b} (fg : Steps Distributes f g) (ab : Steps Distributes a b)
    (l : String) : Steps Distributes (f.subst 0 (Raw.held l a)) (g.subst 0 (Raw.held l b)) := by
  have held := (ab.map (fun t ↦ t.subst 0 (.closed l a)) (fun h ↦ h.under_subst _ _)).trans
    (dist_value b (ab.map (Raw.closed l) Distributes.inClosed) 0)
  exact (fg.map (fun t ↦ t.subst 0 (Raw.held l a)) (fun h ↦ h.under_subst _ _)).trans
    (dist_value g held 0)

private theorem Matches.names {a b} (h : Matches a b) (p : a.isNames = true) :
    b.isNames = true := by
  induction h with
  | product _ _ hl hr =>
      simp only [Raw.isNames, Bool.and_eq_true] at p ⊢
      exact ⟨hl p.1, hr p.2⟩
  | _ => first | rfl | cases p

theorem match_distribution {t a b} (h : Matches t a) (d : Distributes t b) :
    ∃ c, Steps Distributes a c ∧ Matches b c := by
  induction h generalizing b with
  | name | one | zero => cases d
  | closed l _ ih =>
      cases d with
      | inClosed d =>
          obtain ⟨c, sc, mc⟩ := ih d
          exact ⟨_, sc.map (Raw.closed l) Distributes.inClosed, .closed l mc⟩
  | opened l _ ih =>
      cases d with
      | inOpened d =>
          obtain ⟨c, sc, mc⟩ := ih d
          exact ⟨_, sc.map (Raw.opened l) Distributes.inOpened, .opened l mc⟩
  | sum hl hr il ir =>
      cases d with
      | inSumLeft d =>
          obtain ⟨_, sc, mc⟩ := il d
          exact ⟨_, dist_sum sc (.refl _), .sum mc hr⟩
      | inSumRight d =>
          obtain ⟨_, sc, mc⟩ := ir d
          exact ⟨_, dist_sum (.refl _) sc, .sum hl mc⟩
      | sumZeroLeft => cases hl; exact ⟨_, .single .sumZeroLeft, hr⟩
      | sumZeroRight => cases hr; exact ⟨_, .single .sumZeroRight, hl⟩
  | product hl hr il ir =>
      cases d with
      | inProductLeft d =>
          obtain ⟨_, sc, mc⟩ := il d
          exact ⟨_, dist_product sc (.refl _), .product mc hr⟩
      | inProductRight d =>
          obtain ⟨_, sc, mc⟩ := ir d
          exact ⟨_, dist_product (.refl _) sc, .product hl mc⟩
      | productZeroLeft => cases hl; exact ⟨_, .single .productZeroLeft, .zero⟩
      | productOneLeft => cases hl; exact ⟨_, .single .productOneLeft, hr⟩
      | productZeroRight => cases hr; exact ⟨_, .single .productZeroRight, .zero⟩
      | productOneRight => cases hr; exact ⟨_, .single .productOneRight, hl⟩
      | productSumLeft =>
          cases hl with
          | sum h1 h2 =>
              exact ⟨_, .single .productSumLeft, .sum (.product h1 hr) (.product h2 hr)⟩
      | productSumRight =>
          cases hr with
          | sum h1 h2 =>
              exact ⟨_, .single .productSumRight, .sum (.product hl h1) (.product hl h2)⟩
  | meet hl hr il ir =>
      cases d with
      | inMeetLeft d =>
          obtain ⟨_, sc, mc⟩ := il d
          exact ⟨_, dist_meet sc (.refl _), .meet mc hr⟩
      | inMeetRight d =>
          obtain ⟨_, sc, mc⟩ := ir d
          exact ⟨_, dist_meet (.refl _) sc, .meet hl mc⟩
      | meetSumLeft =>
          cases hl with
          | sum h1 h2 =>
              exact ⟨_, .single .meetSumLeft, .sum (.meet h1 hr) (.meet h2 hr)⟩
      | meetSumRight =>
          cases hr with
          | sum h1 h2 =>
              exact ⟨_, .single .meetSumRight, .sum (.meet hl h1) (.meet hl h2)⟩
      | meetZeroLeft => cases hl; exact ⟨_, .single .meetZeroLeft, .zero⟩
      | meetOneLeft p => cases hl; exact ⟨_, .single (.meetOneLeft (hr.names p)), .one⟩
      | meetProductLeft p =>
          cases hl with
          | product h1 h2 =>
              exact ⟨_, .single (.meetProductLeft (hr.names p)),
                .product (.meet h1 hr) (.meet h2 hr)⟩
      | meetZeroRight => cases hr; exact ⟨_, .single .meetZeroRight, .zero⟩
      | meetOneRight p => cases hr; exact ⟨_, .single (.meetOneRight (hl.names p)), .one⟩
      | meetProductRight p =>
          cases hr with
          | product h1 h2 =>
              exact ⟨_, .single (.meetProductRight (hl.names p)),
                .product (.meet hl h1) (.meet hl h2)⟩
      | miss p => cases hl; cases hr; exact ⟨_, .single (.miss p), .one⟩
      | missExchanged p => cases hl; cases hr; exact ⟨_, .single (.missExchanged p), .one⟩
      | closedOnClosed => cases hl; cases hr; exact ⟨_, .single (.closedOnClosed), .one⟩
      | openedOnOpened => cases hl; cases hr; exact ⟨_, .single (.openedOnOpened), .one⟩
  | close l hf ha ihf iha =>
      cases d with
      | miss ne => exact False.elim (ne rfl)
      | inMeetLeft d =>
          cases d with
          | inOpened d =>
              obtain ⟨_, sc, mc⟩ := ihf d
              exact ⟨_, dist_result sc (.refl _) l, .close l mc ha⟩
      | inMeetRight d =>
          cases d with
          | inClosed d =>
              obtain ⟨_, sc, mc⟩ := iha d
              exact ⟨_, dist_result (.refl _) sc l, .close l hf mc⟩
  | exchanged l hf ha ihf iha =>
      cases d with
      | missExchanged ne => exact False.elim (ne rfl)
      | inMeetLeft d =>
          cases d with
          | inClosed d =>
              obtain ⟨_, sc, mc⟩ := iha d
              exact ⟨_, dist_result (.refl _) sc l, .exchanged l hf mc⟩
      | inMeetRight d =>
          cases d with
          | inOpened d =>
              obtain ⟨_, sc, mc⟩ := ihf d
              exact ⟨_, dist_result sc (.refl _) l, .exchanged l mc ha⟩

private theorem match_distribution_path {t a b} (m : Matches t a) (d : Steps Distributes t b) :
    ∃ c, Steps Distributes a c ∧ Matches b c := by
  induction d generalizing a with
  | refl => exact ⟨_, .refl _, m⟩
  | step first _ ih =>
      obtain ⟨_, da, mb⟩ := match_distribution m first
      obtain ⟨c, dc, mc⟩ := ih mb
      exact ⟨c, da.trans dc, mc⟩

theorem matching_distribution_commute {t a b} (ms : Steps Contracts t a)
    (ds : Steps Distributes t b) : ∃ c, Steps Distributes a c ∧ Steps Contracts b c := by
  induction ms generalizing b with
  | refl => exact ⟨_, ds, .refl _⟩
  | step first _ ih =>
      obtain ⟨_, da, mb⟩ := match_distribution_path first.matches ds
      obtain ⟨c, dc, mc⟩ := ih da
      exact ⟨c, dc, mb.steps.trans mc⟩

end Core
