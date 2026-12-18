import Reference.Commutation

namespace Core

inductive RootDistribution : Raw → Raw → Prop where
  | miss {label other : String} {body content : Raw} : other ≠ label →
      RootDistribution (.meet (.opened label body) (.closed other content)) .one
  | missExchanged {label other : String} {body content : Raw} : other ≠ label →
      RootDistribution (.meet (.closed other content) (.opened label body)) .one
  | openedOnOpened {label other : String} {body body' : Raw} :
      RootDistribution (.meet (.opened label body) (.opened other body')) .one
  | closedOnClosed {label other : String} {content content' : Raw} :
      RootDistribution (.meet (.closed label content) (.closed other content')) .one
  | meetZeroLeft {right : Raw} : RootDistribution (.meet .zero right) .zero
  | meetZeroRight {left : Raw} : RootDistribution (.meet left .zero) .zero
  | meetSumLeft {first second right : Raw} :
      RootDistribution (.meet (.sum first second) right)
        (.sum (.meet first right) (.meet second right))
  | meetSumRight {left first second : Raw} :
      RootDistribution (.meet left (.sum first second))
        (.sum (.meet left first) (.meet left second))
  | meetOneLeft {right : Raw} : right.isNames = true → RootDistribution (.meet .one right) .one
  | meetOneRight {left : Raw} : left.isNames = true → RootDistribution (.meet left .one) .one
  | meetProductLeft {first second right : Raw} : right.isNames = true →
      RootDistribution (.meet (.product first second) right)
        (.product (.meet first right) (.meet second right))
  | meetProductRight {left first second : Raw} : left.isNames = true →
      RootDistribution (.meet left (.product first second))
        (.product (.meet left first) (.meet left second))
  | sumZeroLeft {right : Raw} : RootDistribution (.sum .zero right) right
  | sumZeroRight {left : Raw} : RootDistribution (.sum left .zero) left
  | productZeroLeft {right : Raw} : RootDistribution (.product .zero right) .zero
  | productZeroRight {left : Raw} : RootDistribution (.product left .zero) .zero
  | productOneLeft {right : Raw} : RootDistribution (.product .one right) right
  | productOneRight {left : Raw} : RootDistribution (.product left .one) left
  | productSumLeft {first second right : Raw} :
      RootDistribution (.product (.sum first second) right)
        (.sum (.product first right) (.product second right))
  | productSumRight {left first second : Raw} :
      RootDistribution (.product left (.sum first second))
        (.sum (.product left first) (.product left second))

def DistJoin (a b : Raw) : Prop :=
  ∃ c d, Steps Distributes a c ∧ Steps Distributes b d ∧ Rearranges c d

private theorem DistJoin.refl (a : Raw) : DistJoin a a := ⟨_, _, .refl _, .refl _, .refl _⟩

private theorem DistJoin.symm {a b} (h : DistJoin a b) : DistJoin b a := by
  obtain ⟨c, d, l, r, e⟩ := h
  exact ⟨d, c, r, l, .symm e⟩

private theorem product_interchange (a b c d : Raw) :
    Rearranges (.product (.product a b) (.product c d))
      (.product (.product a c) (.product b d)) := by
  apply Rearranges.trans (.symm (.productAssoc _ _ _))
  apply Rearranges.trans (.product (.refl _) (.productAssoc _ _ _))
  apply Rearranges.trans (.product (.refl _) (.product (.productComm _ _) (.refl _)))
  apply Rearranges.trans (.product (.refl _) (.symm (.productAssoc _ _ _)))
  exact .productAssoc _ _ _

private theorem join_right {a b} (h : Steps Distributes b a) : DistJoin a b :=
  ⟨_, _, .refl _, h, .refl _⟩

private theorem sum_grid {a b c d : Raw} {op : Raw → Raw → Raw}
    (l : ∀ x y z, Distributes (op (.sum x y) z) (.sum (op x z) (op y z)))
    (r : ∀ x y z, Distributes (op x (.sum y z)) (.sum (op x y) (op x z))) :
    DistJoin (.sum (op a (.sum c d)) (op b (.sum c d)))
      (.sum (op (.sum a b) c) (op (.sum a b) d)) :=
  ⟨_, _, dist_sum (.single (r _ _ _)) (.single (r _ _ _)),
    dist_sum (.single (l _ _ _)) (.single (l _ _ _)), sum_interchange _ _ _ _⟩

private theorem product_grid {a b c d : Raw}
    (ab : (Raw.product a b).isNames = true) (cd : (Raw.product c d).isNames = true) :
    DistJoin (.product (.meet a (.product c d)) (.meet b (.product c d)))
      (.product (.meet (.product a b) c) (.meet (.product a b) d)) := by
  simp only [Raw.isNames, Bool.and_eq_true] at ab cd
  exact ⟨_, _, dist_product (.single (.meetProductRight ab.1)) (.single (.meetProductRight ab.2)),
    dist_product (.single (.meetProductLeft cd.1)) (.single (.meetProductLeft cd.2)),
    product_interchange _ _ _ _⟩

theorem root_join {t a b} (ha : RootDistribution t a) (hb : RootDistribution t b) :
    DistJoin a b := by
  cases ha <;> cases hb <;> try exact .refl _
  all_goals try contradiction
  all_goals try exact ⟨_, _, .refl _, .single (by constructor), .refl _⟩
  all_goals try exact ⟨_, _, .single (by constructor), .refl _, .refl _⟩
  all_goals first
    | exact sum_grid (op := Raw.product) (fun _ _ _ ↦ .productSumLeft)
        (fun _ _ _ ↦ .productSumRight)
    | exact DistJoin.symm (sum_grid (op := Raw.product)
        (fun _ _ _ ↦ .productSumLeft) (fun _ _ _ ↦ .productSumRight))
    | exact sum_grid (op := Raw.meet) (fun _ _ _ ↦ .meetSumLeft) (fun _ _ _ ↦ .meetSumRight)
    | exact DistJoin.symm (sum_grid (op := Raw.meet)
        (fun _ _ _ ↦ .meetSumLeft) (fun _ _ _ ↦ .meetSumRight))
    | solve
      | apply product_grid <;> assumption
      | apply DistJoin.symm; apply product_grid <;> assumption
    | skip
  case meetZeroLeft.meetSumRight =>
    exact join_right ((dist_sum (.single .meetZeroLeft) (.single .meetZeroLeft)).trans
      (.single .sumZeroLeft))
  case meetSumRight.meetZeroLeft =>
    apply DistJoin.symm
    exact join_right ((dist_sum (.single .meetZeroLeft) (.single .meetZeroLeft)).trans
      (.single .sumZeroLeft))
  case meetZeroRight.meetSumLeft =>
    exact join_right ((dist_sum (.single .meetZeroRight) (.single .meetZeroRight)).trans
      (.single .sumZeroLeft))
  case meetSumLeft.meetZeroRight =>
    apply DistJoin.symm
    exact join_right ((dist_sum (.single .meetZeroRight) (.single .meetZeroRight)).trans
      (.single .sumZeroLeft))
  case productZeroLeft.productSumRight =>
    exact join_right ((dist_sum (.single .productZeroLeft) (.single .productZeroLeft)).trans
      (.single .sumZeroLeft))
  case productSumRight.productZeroLeft =>
    apply DistJoin.symm
    exact join_right ((dist_sum (.single .productZeroLeft) (.single .productZeroLeft)).trans
      (.single .sumZeroLeft))
  case productZeroRight.productSumLeft =>
    exact join_right ((dist_sum (.single .productZeroRight) (.single .productZeroRight)).trans
      (.single .sumZeroLeft))
  case productSumLeft.productZeroRight =>
    apply DistJoin.symm
    exact join_right ((dist_sum (.single .productZeroRight) (.single .productZeroRight)).trans
      (.single .sumZeroLeft))
  case productOneLeft.productSumRight =>
    exact join_right (dist_sum (.single .productOneLeft) (.single .productOneLeft))
  case productSumRight.productOneLeft =>
    apply DistJoin.symm
    exact join_right (dist_sum (.single .productOneLeft) (.single .productOneLeft))
  case productOneRight.productSumLeft =>
    exact join_right (dist_sum (.single .productOneRight) (.single .productOneRight))
  case productSumLeft.productOneRight =>
    apply DistJoin.symm
    exact join_right (dist_sum (.single .productOneRight) (.single .productOneRight))
  case meetOneLeft.meetProductRight =>
    rename_i guard
    simp only [Raw.isNames, Bool.and_eq_true] at guard
    exact join_right ((dist_product (.single (.meetOneLeft guard.1))
      (.single (.meetOneLeft guard.2))).trans (.single .productOneLeft))
  case meetProductRight.meetOneLeft =>
    apply DistJoin.symm
    rename_i guard
    simp only [Raw.isNames, Bool.and_eq_true] at guard
    exact join_right ((dist_product (.single (.meetOneLeft guard.1))
      (.single (.meetOneLeft guard.2))).trans (.single .productOneLeft))
  case meetOneRight.meetProductLeft =>
    rename_i guard _
    simp only [Raw.isNames, Bool.and_eq_true] at guard
    exact join_right ((dist_product (.single (.meetOneRight guard.1))
      (.single (.meetOneRight guard.2))).trans (.single .productOneLeft))
  case meetProductLeft.meetOneRight =>
    apply DistJoin.symm
    rename_i guard _
    simp only [Raw.isNames, Bool.and_eq_true] at guard
    exact join_right ((dist_product (.single (.meetOneRight guard.1))
      (.single (.meetOneRight guard.2))).trans (.single .productOneLeft))

private theorem DistJoin.map {a b} (h : DistJoin a b) (f : Raw → Raw)
    (df : ∀ {x y}, Distributes x y → Distributes (f x) (f y))
    (ef : ∀ {x y}, Rearranges x y → Rearranges (f x) (f y)) : DistJoin (f a) (f b) := by
  obtain ⟨c, d, l, r, e⟩ := h
  exact ⟨_, _, l.map f df, r.map f df, ef e⟩

private theorem dist_square {a b c} (ac : Distributes a c) (bc : Distributes b c) :
    DistJoin a b := ⟨_, _, .single ac, .single bc, .refl _⟩

theorem distribution_local_of_root
    (overlap : ∀ {t a b}, RootDistribution t a → Distributes t b → DistJoin a b)
    {t a b} (l : Distributes t a) (r : Distributes t b) : DistJoin a b := by
  induction l generalizing b with
  | miss h => exact overlap (.miss h) r
  | missExchanged h => exact overlap (.missExchanged h) r
  | openedOnOpened => exact overlap .openedOnOpened r
  | closedOnClosed => exact overlap .closedOnClosed r
  | meetZeroLeft => exact overlap .meetZeroLeft r
  | meetZeroRight => exact overlap .meetZeroRight r
  | meetSumLeft => exact overlap .meetSumLeft r
  | meetSumRight => exact overlap .meetSumRight r
  | meetOneLeft h => exact overlap (.meetOneLeft h) r
  | meetOneRight h => exact overlap (.meetOneRight h) r
  | meetProductLeft h => exact overlap (.meetProductLeft h) r
  | meetProductRight h => exact overlap (.meetProductRight h) r
  | sumZeroLeft => exact overlap .sumZeroLeft r
  | sumZeroRight => exact overlap .sumZeroRight r
  | productZeroLeft => exact overlap .productZeroLeft r
  | productZeroRight => exact overlap .productZeroRight r
  | productOneLeft => exact overlap .productOneLeft r
  | productOneRight => exact overlap .productOneRight r
  | productSumLeft => exact overlap .productSumLeft r
  | productSumRight => exact overlap .productSumRight r
  | inClosed step ih =>
      cases r with
      | inClosed r =>
          exact (ih r).map (Raw.closed _) Distributes.inClosed
            (Rearranges.closed _)
  | inOpened step ih =>
      cases r with
      | inOpened r =>
          exact (ih r).map (Raw.opened _) Distributes.inOpened
            (Rearranges.opened _)
  | inSumLeft step ih =>
      cases r with
      | inSumLeft r =>
          exact (ih r).map (Raw.sum · _) Distributes.inSumLeft
            (fun h ↦ Rearranges.sum h (.refl _))
      | inSumRight r => exact dist_square (.inSumRight r) (.inSumLeft step)
      | sumZeroLeft => exact (overlap .sumZeroLeft (.inSumLeft step)).symm
      | sumZeroRight => exact (overlap .sumZeroRight (.inSumLeft step)).symm
  | inSumRight step ih =>
      cases r with
      | inSumRight r =>
          exact (ih r).map (Raw.sum _) Distributes.inSumRight
            (fun h ↦ Rearranges.sum (.refl _) h)
      | inSumLeft r => exact dist_square (.inSumLeft r) (.inSumRight step)
      | sumZeroLeft => exact (overlap .sumZeroLeft (.inSumRight step)).symm
      | sumZeroRight => exact (overlap .sumZeroRight (.inSumRight step)).symm
  | inMeetLeft step ih =>
      cases r with
      | inMeetLeft r =>
          exact (ih r).map (Raw.meet · _) Distributes.inMeetLeft
            (fun h ↦ Rearranges.meet h (.refl _))
      | inMeetRight r => exact dist_square (.inMeetRight r) (.inMeetLeft step)
      | miss h => exact (overlap (.miss h) (.inMeetLeft step)).symm
      | missExchanged h => exact (overlap (.missExchanged h) (.inMeetLeft step)).symm
      | openedOnOpened => exact (overlap .openedOnOpened (.inMeetLeft step)).symm
      | closedOnClosed => exact (overlap .closedOnClosed (.inMeetLeft step)).symm
      | meetZeroLeft => exact (overlap .meetZeroLeft (.inMeetLeft step)).symm
      | meetZeroRight => exact (overlap .meetZeroRight (.inMeetLeft step)).symm
      | meetSumLeft => exact (overlap .meetSumLeft (.inMeetLeft step)).symm
      | meetSumRight => exact (overlap .meetSumRight (.inMeetLeft step)).symm
      | meetOneLeft h => exact (overlap (.meetOneLeft h) (.inMeetLeft step)).symm
      | meetOneRight h => exact (overlap (.meetOneRight h) (.inMeetLeft step)).symm
      | meetProductLeft h => exact (overlap (.meetProductLeft h) (.inMeetLeft step)).symm
      | meetProductRight h => exact (overlap (.meetProductRight h) (.inMeetLeft step)).symm
  | inMeetRight step ih =>
      cases r with
      | inMeetRight r =>
          exact (ih r).map (Raw.meet _) Distributes.inMeetRight
            (fun h ↦ Rearranges.meet (.refl _) h)
      | inMeetLeft r => exact dist_square (.inMeetLeft r) (.inMeetRight step)
      | miss h => exact (overlap (.miss h) (.inMeetRight step)).symm
      | missExchanged h => exact (overlap (.missExchanged h) (.inMeetRight step)).symm
      | openedOnOpened => exact (overlap .openedOnOpened (.inMeetRight step)).symm
      | closedOnClosed => exact (overlap .closedOnClosed (.inMeetRight step)).symm
      | meetZeroLeft => exact (overlap .meetZeroLeft (.inMeetRight step)).symm
      | meetZeroRight => exact (overlap .meetZeroRight (.inMeetRight step)).symm
      | meetSumLeft => exact (overlap .meetSumLeft (.inMeetRight step)).symm
      | meetSumRight => exact (overlap .meetSumRight (.inMeetRight step)).symm
      | meetOneLeft h => exact (overlap (.meetOneLeft h) (.inMeetRight step)).symm
      | meetOneRight h => exact (overlap (.meetOneRight h) (.inMeetRight step)).symm
      | meetProductLeft h => exact (overlap (.meetProductLeft h) (.inMeetRight step)).symm
      | meetProductRight h => exact (overlap (.meetProductRight h) (.inMeetRight step)).symm
  | inProductLeft step ih =>
      cases r with
      | inProductLeft r =>
          exact (ih r).map (Raw.product · _) Distributes.inProductLeft
            (fun h ↦ Rearranges.product h (.refl _))
      | inProductRight r => exact dist_square (.inProductRight r) (.inProductLeft step)
      | productZeroLeft => exact (overlap .productZeroLeft (.inProductLeft step)).symm
      | productZeroRight => exact (overlap .productZeroRight (.inProductLeft step)).symm
      | productOneLeft => exact (overlap .productOneLeft (.inProductLeft step)).symm
      | productOneRight => exact (overlap .productOneRight (.inProductLeft step)).symm
      | productSumLeft => exact (overlap .productSumLeft (.inProductLeft step)).symm
      | productSumRight => exact (overlap .productSumRight (.inProductLeft step)).symm
  | inProductRight step ih =>
      cases r with
      | inProductRight r =>
          exact (ih r).map (Raw.product _) Distributes.inProductRight
            (fun h ↦ Rearranges.product (.refl _) h)
      | inProductLeft r => exact dist_square (.inProductLeft r) (.inProductRight step)
      | productZeroLeft => exact (overlap .productZeroLeft (.inProductRight step)).symm
      | productZeroRight => exact (overlap .productZeroRight (.inProductRight step)).symm
      | productOneLeft => exact (overlap .productOneLeft (.inProductRight step)).symm
      | productOneRight => exact (overlap .productOneRight (.inProductRight step)).symm
      | productSumLeft => exact (overlap .productSumLeft (.inProductRight step)).symm
      | productSumRight => exact (overlap .productSumRight (.inProductRight step)).symm

private theorem Distributes.names {a b} (h : Distributes a b) (p : a.isNames = true) :
    b.isNames = true := by
  induction h <;> simp_all [Raw.isNames]

private theorem nested {t a b} (root : RootDistribution t a) (step : Distributes t b) :
    DistJoin a b := by
  cases step <;> try solve | apply root_join root; constructor <;> assumption
  all_goals rename_i inner
  all_goals cases root
  all_goals try solve | cases inner
  all_goals try exact .refl _
  all_goals try solve | exact dist_square inner (by constructor!)
  all_goals try solve
    | exact join_right (.single (by first
        | exact .productZeroLeft | exact .productZeroRight | exact .meetZeroLeft
        | exact .meetZeroRight))
  all_goals try solve | exact join_right (.single (.meetOneLeft (inner.names (by assumption))))
  all_goals try solve | exact join_right (.single (.meetOneRight (inner.names (by assumption))))
  case inProductRight.productSumLeft =>
    exact ⟨_, _, dist_sum (.single (.inProductRight inner)) (.single (.inProductRight inner)),
      .single (.productSumLeft), .refl _⟩
  case inProductLeft.productSumRight =>
    exact ⟨_, _, dist_sum (.single (.inProductLeft inner)) (.single (.inProductLeft inner)),
      .single (.productSumRight), .refl _⟩
  case inMeetRight.meetSumLeft =>
    exact ⟨_, _, dist_sum (.single (.inMeetRight inner)) (.single (.inMeetRight inner)),
      .single (.meetSumLeft), .refl _⟩
  case inMeetLeft.meetSumRight =>
    exact ⟨_, _, dist_sum (.single (.inMeetLeft inner)) (.single (.inMeetLeft inner)),
      .single (.meetSumRight), .refl _⟩
  case inMeetRight.meetProductLeft =>
    exact ⟨_, _, dist_product (.single (.inMeetRight inner)) (.single (.inMeetRight inner)),
      .single (.meetProductLeft (inner.names (by assumption))), .refl _⟩
  case inMeetLeft.meetProductRight =>
    exact ⟨_, _, dist_product (.single (.inMeetLeft inner)) (.single (.inMeetLeft inner)),
      .single (.meetProductRight (inner.names (by assumption))), .refl _⟩
  all_goals cases inner
  all_goals try solve | exact join_right (.single (by constructor! <;> assumption))
  case inProductLeft.productSumLeft.inSumLeft =>
    exact dist_square (.inSumLeft (.inProductLeft (by assumption))) (.productSumLeft)
  case inProductLeft.productSumLeft.sumZeroLeft =>
    exact DistJoin.symm (join_right (.step (.inSumLeft .productZeroLeft) (.single .sumZeroLeft)))
  case inProductLeft.productSumLeft.inSumRight =>
    exact dist_square (.inSumRight (.inProductLeft (by assumption))) (.productSumLeft)
  case inProductLeft.productSumLeft.sumZeroRight =>
    exact DistJoin.symm (join_right (.step (.inSumRight .productZeroLeft) (.single .sumZeroRight)))
  case inProductRight.productSumRight.inSumLeft =>
    exact dist_square (.inSumLeft (.inProductRight (by assumption))) (.productSumRight)
  case inProductRight.productSumRight.sumZeroLeft =>
    exact DistJoin.symm (join_right (.step (.inSumLeft .productZeroRight) (.single .sumZeroLeft)))
  case inProductRight.productSumRight.inSumRight =>
    exact dist_square (.inSumRight (.inProductRight (by assumption))) (.productSumRight)
  case inProductRight.productSumRight.sumZeroRight =>
    exact DistJoin.symm (join_right (.step (.inSumRight .productZeroRight) (.single .sumZeroRight)))
  case inMeetLeft.meetSumLeft.inSumLeft =>
    exact dist_square (.inSumLeft (.inMeetLeft (by assumption))) (.meetSumLeft)
  case inMeetLeft.meetSumLeft.sumZeroLeft =>
    exact DistJoin.symm (join_right (.step (.inSumLeft .meetZeroLeft) (.single .sumZeroLeft)))
  case inMeetLeft.meetSumLeft.inSumRight =>
    exact dist_square (.inSumRight (.inMeetLeft (by assumption))) (.meetSumLeft)
  case inMeetLeft.meetSumLeft.sumZeroRight =>
    exact DistJoin.symm (join_right (.step (.inSumRight .meetZeroLeft) (.single .sumZeroRight)))
  case inMeetRight.meetSumRight.inSumLeft =>
    exact dist_square (.inSumLeft (.inMeetRight (by assumption))) (.meetSumRight)
  case inMeetRight.meetSumRight.sumZeroLeft =>
    exact DistJoin.symm (join_right (.step (.inSumLeft .meetZeroRight) (.single .sumZeroLeft)))
  case inMeetRight.meetSumRight.inSumRight =>
    exact dist_square (.inSumRight (.inMeetRight (by assumption))) (.meetSumRight)
  case inMeetRight.meetSumRight.sumZeroRight =>
    exact DistJoin.symm (join_right (.step (.inSumRight .meetZeroRight) (.single .sumZeroRight)))
  case inMeetLeft.meetProductLeft.inProductLeft =>
    exact dist_square (.inProductLeft (.inMeetLeft (by assumption)))
      (.meetProductLeft (by assumption))
  case inMeetLeft.meetProductLeft.productZeroLeft =>
    exact ⟨_, _, .step (.inProductLeft .meetZeroLeft) (.single .productZeroLeft),
      .single .meetZeroLeft, .refl _⟩
  case inMeetLeft.meetProductLeft.productOneLeft =>
    exact DistJoin.symm (join_right (.step (.inProductLeft (.meetOneLeft (by assumption)))
      (.single .productOneLeft)))
  case inMeetLeft.meetProductLeft.productSumLeft =>
    rename_i g _ _
    exact ⟨_, _, .step (.inProductLeft .meetSumLeft) (.single .productSumLeft),
      .step .meetSumLeft (dist_sum (.single (.meetProductLeft g))
        (.single (.meetProductLeft g))), .refl _⟩
  case inMeetLeft.meetProductLeft.inProductRight =>
    exact dist_square (.inProductRight (.inMeetLeft (by assumption)))
      (.meetProductLeft (by assumption))
  case inMeetLeft.meetProductLeft.productZeroRight =>
    exact ⟨_, _, .step (.inProductRight .meetZeroLeft) (.single .productZeroRight),
      .single .meetZeroLeft, .refl _⟩
  case inMeetLeft.meetProductLeft.productOneRight =>
    exact DistJoin.symm (join_right (.step (.inProductRight (.meetOneLeft (by assumption)))
      (.single .productOneRight)))
  case inMeetLeft.meetProductLeft.productSumRight =>
    rename_i g _ _
    exact ⟨_, _, .step (.inProductRight .meetSumLeft) (.single .productSumRight),
      .step .meetSumLeft (dist_sum (.single (.meetProductLeft g))
        (.single (.meetProductLeft g))), .refl _⟩
  case inMeetRight.meetProductRight.inProductLeft =>
    exact dist_square (.inProductLeft (.inMeetRight (by assumption)))
      (.meetProductRight (by assumption))
  case inMeetRight.meetProductRight.productZeroLeft =>
    exact ⟨_, _, .step (.inProductLeft .meetZeroRight) (.single .productZeroLeft),
      .single .meetZeroRight, .refl _⟩
  case inMeetRight.meetProductRight.productOneLeft =>
    exact DistJoin.symm (join_right (.step (.inProductLeft (.meetOneRight (by assumption)))
      (.single .productOneLeft)))
  case inMeetRight.meetProductRight.productSumLeft =>
    rename_i g _ _
    exact ⟨_, _, .step (.inProductLeft .meetSumRight) (.single .productSumLeft),
      .step .meetSumRight (dist_sum (.single (.meetProductRight g))
        (.single (.meetProductRight g))), .refl _⟩
  case inMeetRight.meetProductRight.inProductRight =>
    exact dist_square (.inProductRight (.inMeetRight (by assumption)))
      (.meetProductRight (by assumption))
  case inMeetRight.meetProductRight.productZeroRight =>
    exact ⟨_, _, .step (.inProductRight .meetZeroRight) (.single .productZeroRight),
      .single .meetZeroRight, .refl _⟩
  case inMeetRight.meetProductRight.productOneRight =>
    exact DistJoin.symm (join_right (.step (.inProductRight (.meetOneRight (by assumption)))
      (.single .productOneRight)))
  case inMeetRight.meetProductRight.productSumRight =>
    rename_i g _ _
    exact ⟨_, _, .step (.inProductRight .meetSumRight) (.single .productSumRight),
      .step .meetSumRight (dist_sum (.single (.meetProductRight g))
        (.single (.meetProductRight g))), .refl _⟩

theorem distribution_local {t a b} (l : Distributes t a) (r : Distributes t b) : DistJoin a b :=
  distribution_local_of_root nested l r

end Core
