import Reference.Reduce
import Reference.Subst

namespace Core

inductive CommaStep : Raw → Raw → Prop where
  | swap {left right : Raw} : CommaStep (.merge left right) (.merge right left)
  | regroup {first second third : Raw} :
      CommaStep (.merge first (.merge second third)) (.merge (.merge first second) third)
  | ungroup {first second third : Raw} :
      CommaStep (.merge (.merge first second) third) (.merge first (.merge second third))
  | dropUnit {left : Raw} : CommaStep (.merge left .empty) left
  | addUnit {left : Raw} : CommaStep left (.merge left .empty)
  | inFilled {label : String} {content content' : Raw} : CommaStep content content' →
      CommaStep (.filled label content) (.filled label content')
  | inOpened {label : String} {body body' : Raw} : CommaStep body body' →
      CommaStep (.opened label body) (.opened label body')
  | inMergeLeft {left left' right : Raw} : CommaStep left left' →
      CommaStep (.merge left right) (.merge left' right)
  | inMergeRight {left right right' : Raw} : CommaStep right right' →
      CommaStep (.merge left right) (.merge left right')
  | inMeetLeft {f f' v : Raw} : CommaStep f f' → CommaStep (.meet f v) (.meet f' v)
  | inMeetRight {f v v' : Raw} : CommaStep v v' → CommaStep (.meet f v) (.meet f v')

inductive Same : Raw → Raw → Prop where
  | refl (t : Raw) : Same t t
  | step {t u w : Raw} : CommaStep t u → Same u w → Same t w

theorem Same.single {a b : Raw} (h : CommaStep a b) : Same a b := .step h (.refl _)

theorem Same.trans {a b c : Raw} (h1 : Same a b) (h2 : Same b c) : Same a c := by
  induction h1 with
  | refl => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem CommaStep.symm {a b : Raw} (h : CommaStep a b) : CommaStep b a := by
  induction h with
  | swap => exact .swap
  | regroup => exact .ungroup
  | ungroup => exact .regroup
  | dropUnit => exact .addUnit
  | addUnit => exact .dropUnit
  | inFilled _ ih => exact .inFilled ih
  | inOpened _ ih => exact .inOpened ih
  | inMergeLeft _ ih => exact .inMergeLeft ih
  | inMergeRight _ ih => exact .inMergeRight ih
  | inMeetLeft _ ih => exact .inMeetLeft ih
  | inMeetRight _ ih => exact .inMeetRight ih

theorem Same.symm {a b : Raw} (h : Same a b) : Same b a := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact ih.trans (.single s.symm)

theorem Same.map (C : Raw → Raw) (hC : ∀ {a b}, CommaStep a b → CommaStep (C a) (C b))
    {a b : Raw} (h : Same a b) : Same (C a) (C b) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (hC s) ih

theorem Same.filled {label : String} {a a' : Raw} (h : Same a a') :
    Same (.filled label a) (.filled label a') :=
  Same.map (Raw.filled label) CommaStep.inFilled h

theorem Same.opened {label : String} {a a' : Raw} (h : Same a a') :
    Same (.opened label a) (.opened label a') :=
  Same.map (Raw.opened label) CommaStep.inOpened h

theorem Same.merge {a a' b b' : Raw} (ha : Same a a') (hb : Same b b') :
    Same (.merge a b) (.merge a' b') :=
  (Same.map (Raw.merge · b) CommaStep.inMergeLeft ha).trans
    (Same.map (Raw.merge a') CommaStep.inMergeRight hb)

theorem Same.meet {a a' b b' : Raw} (ha : Same a a') (hb : Same b b') :
    Same (.meet a b) (.meet a' b') :=
  (Same.map (Raw.meet · b) CommaStep.inMeetLeft ha).trans
    (Same.map (Raw.meet a') CommaStep.inMeetRight hb)

theorem Same.swap (left right : Raw) : Same (.merge left right) (.merge right left) :=
  .single .swap

theorem Same.regroup (first second third : Raw) :
    Same (.merge first (.merge second third)) (.merge (.merge first second) third) :=
  .single .regroup

theorem Same.unit (left : Raw) : Same (.merge left .empty) left := .single .dropUnit

theorem commaStep_lift {t u : Raw} (h : CommaStep t u) : ∀ c, CommaStep (t.lift c) (u.lift c) := by
  induction h with
  | swap => intro c; exact .swap
  | regroup => intro c; exact .regroup
  | ungroup => intro c; exact .ungroup
  | dropUnit => intro c; exact .dropUnit
  | addUnit => intro c; exact .addUnit
  | inFilled _ ih => intro c; exact .inFilled (ih _)
  | inOpened _ ih => intro c; exact .inOpened (ih _)
  | inMergeLeft _ ih => intro c; exact .inMergeLeft (ih c)
  | inMergeRight _ ih => intro c; exact .inMergeRight (ih c)
  | inMeetLeft _ ih => intro c; exact .inMeetLeft (ih c)
  | inMeetRight _ ih => intro c; exact .inMeetRight (ih c)

theorem commaStep_subst {t u : Raw} (h : CommaStep t u) :
    ∀ j s, CommaStep (t.subst j s) (u.subst j s) := by
  induction h with
  | swap => intro j s; exact .swap
  | regroup => intro j s; exact .regroup
  | ungroup => intro j s; exact .ungroup
  | dropUnit => intro j s; exact .dropUnit
  | addUnit => intro j s; exact .addUnit
  | inFilled _ ih => intro j s; exact .inFilled (ih _ _)
  | inOpened _ ih => intro j s; exact .inOpened (ih _ _)
  | inMergeLeft _ ih => intro j s; exact .inMergeLeft (ih j s)
  | inMergeRight _ ih => intro j s; exact .inMergeRight (ih j s)
  | inMeetLeft _ ih => intro j s; exact .inMeetLeft (ih j s)
  | inMeetRight _ ih => intro j s; exact .inMeetRight (ih j s)

theorem same_lift {s s' : Raw} (h : Same s s') (c : Nat) : Same (s.lift c) (s'.lift c) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (commaStep_lift r c) ih

theorem same_subst (t : Raw) : ∀ (j : Nat) {s s' : Raw}, Same s s' →
    Same (t.subst j s) (t.subst j s') := by
  induction t with
  | name n =>
      intro j s s' h
      simp only [Raw.subst]
      split
      · exact h
      · exact .refl _
  | filled label content ih => intro j s s' h; exact (ih _ (same_lift h 0)).filled
  | opened label body ih => intro j s s' h; exact (ih _ (same_lift h 0)).opened
  | empty => intro j s s' h; exact .refl _
  | merge left right ihl ihr => intro j s s' h; exact (ihl j h).merge (ihr j h)
  | meet left right ihl ihr => intro j s s' h; exact (ihl j h).meet (ihr j h)

theorem same_subst_left {t t' : Raw} (h : Same t t') (j : Nat) (s : Raw) :
    Same (t.subst j s) (t'.subst j s) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (commaStep_subst r j s) ih

theorem same_unrolled (label : String) {content content' : Raw} (h : Same content content') :
    Same (Raw.unrolled label content) (Raw.unrolled label content') :=
  (same_subst_left h 0 _).trans
    (same_subst content' 0 (Same.meet (.refl _) (Same.filled h)))

theorem reds_drop_unit_function (f v : Raw) : Reds (.meet (.merge f .empty) v) (.meet f v) :=
  .step .distributeLeft (.step (.inMergeRight .nothingLeft) (.single .unitRight))

theorem reds_drop_unit_argument (label : String) (body v : Raw) :
    Reds (.meet (.opened label body) (.merge v .empty)) (.meet (.opened label body) v) :=
  .step .distributeRight (.step (.inMergeRight .nothingRight) (.single .unitRight))

def Joinable (a b : Raw) : Prop := ∃ v w, Reds a v ∧ Reds b w ∧ Same v w

theorem Joinable.of_reds {a b : Raw} (h : Reds b a) : Joinable a b := ⟨a, a, .refl _, h, .refl _⟩

theorem Joinable.of_red_same {a b b' : Raw} (h : Red b b') (s : Same a b') : Joinable a b :=
  ⟨a, b', .refl _, .single h, s⟩

theorem Joinable.map (C : Raw → Raw) (hR : ∀ {a b}, Red a b → Red (C a) (C b))
    (hS : ∀ {a b}, CommaStep a b → CommaStep (C a) (C b)) {a b : Raw} (h : Joinable a b) :
    Joinable (C a) (C b) := by
  obtain ⟨v, w, hv, hw, s⟩ := h
  exact ⟨C v, C w, Reds.map C hR hv, Reds.map C hR hw, Same.map C hS s⟩

theorem commaStep_joinable {t u : Raw} (h : CommaStep t u) :
    ∀ t', Red t t' → Joinable t' u := by
  induction h with
  | swap =>
      intro t' r
      cases r with
      | unitLeft => exact .of_reds (.single .unitRight)
      | unitRight => exact .of_reds (.single .unitLeft)
      | inMergeLeft r => exact .of_red_same (.inMergeRight r) (.single .swap)
      | inMergeRight r => exact .of_red_same (.inMergeLeft r) (.single .swap)
  | regroup =>
      intro t' r
      cases r with
      | unitLeft => exact .of_reds (.single (.inMergeLeft .unitLeft))
      | inMergeLeft r => exact .of_red_same (.inMergeLeft (.inMergeLeft r)) (.single .regroup)
      | inMergeRight r =>
          cases r with
          | unitLeft => exact .of_reds (.single (.inMergeLeft .unitRight))
          | unitRight => exact .of_reds (.single .unitRight)
          | inMergeLeft r =>
              exact .of_red_same (.inMergeLeft (.inMergeRight r)) (.single .regroup)
          | inMergeRight r => exact .of_red_same (.inMergeRight r) (.single .regroup)
  | ungroup =>
      intro t' r
      cases r with
      | unitRight => exact .of_reds (.single (.inMergeRight .unitRight))
      | inMergeRight r =>
          exact .of_red_same (.inMergeRight (.inMergeRight r)) (.single .ungroup)
      | inMergeLeft r =>
          cases r with
          | unitLeft => exact .of_reds (.single .unitLeft)
          | unitRight => exact .of_reds (.single (.inMergeRight .unitLeft))
          | inMergeLeft r => exact .of_red_same (.inMergeLeft r) (.single .ungroup)
          | inMergeRight r =>
              exact .of_red_same (.inMergeRight (.inMergeLeft r)) (.single .ungroup)
  | dropUnit =>
      intro t' r
      cases r with
      | unitLeft => exact .of_reds (.refl _)
      | unitRight => exact .of_reds (.refl _)
      | inMergeLeft r => exact ⟨_, _, .single .unitRight, .single r, .refl _⟩
      | inMergeRight r => cases r
  | addUnit =>
      intro t' r
      exact .of_reds (.step .unitRight (.single r))
  | inFilled _ ih =>
      intro t' r
      cases r with
      | inFilled r => exact (ih _ r).map (Raw.filled _) .inFilled .inFilled
  | inOpened _ ih =>
      intro t' r
      cases r with
      | inOpened r => exact (ih _ r).map (Raw.opened _) .inOpened .inOpened
  | @inMergeLeft left left' right h ih =>
      intro t' r
      cases r with
      | unitLeft =>
          cases h with
          | addUnit => exact .of_reds (.step (.inMergeLeft .unitLeft) (.single .unitLeft))
      | unitRight => exact .of_red_same .unitRight (.single h)
      | inMergeLeft r => exact (ih _ r).map (Raw.merge · right) .inMergeLeft .inMergeLeft
      | inMergeRight r => exact .of_red_same (.inMergeRight r) (.single (.inMergeLeft h))
  | @inMergeRight left right right' h ih =>
      intro t' r
      cases r with
      | unitLeft => exact .of_red_same .unitLeft (.single h)
      | unitRight =>
          cases h with
          | addUnit => exact .of_reds (.step (.inMergeRight .unitLeft) (.single .unitRight))
      | inMergeLeft r => exact .of_red_same (.inMergeLeft r) (.single (.inMergeRight h))
      | inMergeRight r => exact (ih _ r).map (Raw.merge left) .inMergeRight .inMergeRight
  | @inMeetLeft f g v h ih =>
      intro t' r
      cases r with
      | fill =>
          cases h with
          | inOpened hb =>
              exact .of_red_same .fill (.single (commaStep_subst hb 0 _))
          | addUnit => exact .of_reds ((reds_drop_unit_function _ _).trans (.single .fill))
      | miss hne =>
          cases h with
          | inOpened => exact .of_reds (.single (.miss hne))
          | addUnit =>
              exact .of_reds ((reds_drop_unit_function _ _).trans (.single (.miss hne)))
      | mapOnMap =>
          cases h with
          | inOpened => exact .of_reds (.single .mapOnMap)
          | addUnit => exact .of_reds ((reds_drop_unit_function _ _).trans (.single .mapOnMap))
      | filledLeft =>
          cases h with
          | inFilled => exact .of_reds (.single .filledLeft)
          | addUnit =>
              exact .of_reds ((reds_drop_unit_function _ _).trans (.single .filledLeft))
      | nothingRight => exact .of_reds (.single .nothingRight)
      | distributeRight =>
          cases h with
          | inOpened hb =>
              exact .of_red_same .distributeRight
                (Same.merge (.single (.inMeetLeft (.inOpened hb)))
                  (.single (.inMeetLeft (.inOpened hb))))
          | addUnit =>
              exact .of_reds ((reds_drop_unit_function _ _).trans (.single .distributeRight))
      | distributeLeft =>
          cases h with
          | swap => exact .of_red_same .distributeLeft (.single .swap)
          | regroup =>
              exact ⟨_, _, .single (.inMergeRight .distributeLeft),
                .step .distributeLeft (.single (.inMergeLeft .distributeLeft)), .single .regroup⟩
          | ungroup =>
              exact ⟨_, _, .single (.inMergeLeft .distributeLeft),
                .step .distributeLeft (.single (.inMergeRight .distributeLeft)), .single .ungroup⟩
          | dropUnit =>
              exact ⟨_, _, .step (.inMergeRight .nothingLeft) (.single .unitRight), .refl _,
                .refl _⟩
          | addUnit =>
              exact .of_reds ((reds_drop_unit_function _ _).trans (.single .distributeLeft))
          | inMergeLeft hm =>
              exact .of_red_same .distributeLeft (.single (.inMergeLeft (.inMeetLeft hm)))
          | inMergeRight hm =>
              exact .of_red_same .distributeLeft (.single (.inMergeRight (.inMeetLeft hm)))
      | nothingLeft =>
          cases h with
          | addUnit =>
              exact .of_reds ((reds_drop_unit_function _ _).trans (.single .nothingLeft))
      | inMeetLeft r => exact (ih _ r).map (Raw.meet · v) .inMeetLeft .inMeetLeft
      | inMeetRight r => exact .of_red_same (.inMeetRight r) (.single (.inMeetLeft h))
  | @inMeetRight f v d h ih =>
      intro t' r
      cases r with
      | @fill label body content =>
          cases h with
          | inFilled hc =>
              exact .of_red_same .fill (same_subst body 0 (same_unrolled label (.single hc)))
          | addUnit =>
              exact .of_reds ((reds_drop_unit_argument _ _ _).trans (.single .fill))
      | miss hne =>
          cases h with
          | inFilled => exact .of_reds (.single (.miss hne))
          | addUnit =>
              exact .of_reds ((reds_drop_unit_argument _ _ _).trans (.single (.miss hne)))
      | mapOnMap =>
          cases h with
          | inOpened => exact .of_reds (.single .mapOnMap)
          | addUnit =>
              exact .of_reds ((reds_drop_unit_argument _ _ _).trans (.single .mapOnMap))
      | filledLeft => exact .of_reds (.single .filledLeft)
      | nothingRight =>
          cases h with
          | addUnit =>
              exact .of_reds (.step (.inMeetRight .unitLeft) (.single .nothingRight))
      | distributeRight =>
          cases h with
          | swap => exact .of_red_same .distributeRight (.single .swap)
          | regroup =>
              exact ⟨_, _, .single (.inMergeRight .distributeRight),
                .step .distributeRight (.single (.inMergeLeft .distributeRight)),
                .single .regroup⟩
          | ungroup =>
              exact ⟨_, _, .single (.inMergeLeft .distributeRight),
                .step .distributeRight (.single (.inMergeRight .distributeRight)),
                .single .ungroup⟩
          | dropUnit =>
              exact ⟨_, _, .step (.inMergeRight .nothingRight) (.single .unitRight), .refl _,
                .refl _⟩
          | addUnit =>
              exact .of_reds ((reds_drop_unit_argument _ _ _).trans (.single .distributeRight))
          | inMergeLeft hm =>
              exact .of_red_same .distributeRight
                (.single (.inMergeLeft (.inMeetRight hm)))
          | inMergeRight hm =>
              exact .of_red_same .distributeRight
                (.single (.inMergeRight (.inMeetRight hm)))
      | distributeLeft =>
          exact .of_red_same .distributeLeft
            (Same.merge (.single (.inMeetRight h)) (.single (.inMeetRight h)))
      | nothingLeft => exact .of_reds (.single .nothingLeft)
      | inMeetLeft r => exact .of_red_same (.inMeetLeft r) (.single (.inMeetRight h))
      | inMeetRight r => exact (ih _ r).map (Raw.meet f) .inMeetRight .inMeetRight

def Raw.meetings : Raw → Nat
  | .filled _ content => content.meetings
  | .opened _ body => body.meetings
  | .merge left right => left.meetings + right.meetings
  | .meet left right => left.meetings + right.meetings + 1
  | _ => 0

theorem commaStep_meetings {t u : Raw} (h : CommaStep t u) : t.meetings = u.meetings := by
  induction h <;> simp only [Raw.meetings] at * <;> omega

theorem same_meetings {t u : Raw} (h : Same t u) : t.meetings = u.meetings := by
  induction h with
  | refl => rfl
  | step s _ ih => exact (commaStep_meetings s).trans ih

theorem not_same_simulation :
    ¬ ∀ t u t', Same t u → Red t t' → ∃ u', Reds u u' ∧ Same t' u' := by
  intro hall
  obtain ⟨u', hr, hs⟩ := hall
    (.meet (.merge (.name 0) .empty) (.name 0))
    (.meet (.name 0) (.name 0)) _
    (.single (.inMeetLeft .dropUnit)) .distributeLeft
  cases hr with
  | refl =>
      have h := same_meetings hs
      simp [Raw.meetings] at h
  | step r _ =>
      cases r with
      | inMeetLeft r => cases r
      | inMeetRight r => cases r

end Core
