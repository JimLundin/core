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
  | inAppFunction {f f' v : Raw} : CommaStep f f' → CommaStep (.app f v) (.app f' v)
  | inAppArgument {f v v' : Raw} : CommaStep v v' → CommaStep (.app f v) (.app f v')
  | inDefineValue {v v' b : Raw} : CommaStep v v' → CommaStep (.define v b) (.define v' b)
  | inDefineBody {v b b' : Raw} : CommaStep b b' → CommaStep (.define v b) (.define v b')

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
  | inAppFunction _ ih => exact .inAppFunction ih
  | inAppArgument _ ih => exact .inAppArgument ih
  | inDefineValue _ ih => exact .inDefineValue ih
  | inDefineBody _ ih => exact .inDefineBody ih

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

theorem Same.app {a a' b b' : Raw} (ha : Same a a') (hb : Same b b') :
    Same (.app a b) (.app a' b') :=
  (Same.map (Raw.app · b) CommaStep.inAppFunction ha).trans
    (Same.map (Raw.app a') CommaStep.inAppArgument hb)

theorem Same.define {a a' b b' : Raw} (ha : Same a a') (hb : Same b b') :
    Same (.define a b) (.define a' b') :=
  (Same.map (Raw.define · b) CommaStep.inDefineValue ha).trans
    (Same.map (Raw.define a') CommaStep.inDefineBody hb)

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
  | inFilled _ ih => intro c; exact .inFilled (ih c)
  | inOpened _ ih => intro c; exact .inOpened (ih _)
  | inMergeLeft _ ih => intro c; exact .inMergeLeft (ih c)
  | inMergeRight _ ih => intro c; exact .inMergeRight (ih c)
  | inAppFunction _ ih => intro c; exact .inAppFunction (ih c)
  | inAppArgument _ ih => intro c; exact .inAppArgument (ih c)
  | inDefineValue _ ih => intro c; exact .inDefineValue (ih _)
  | inDefineBody _ ih => intro c; exact .inDefineBody (ih _)

theorem commaStep_subst {t u : Raw} (h : CommaStep t u) :
    ∀ j s, CommaStep (t.subst j s) (u.subst j s) := by
  induction h with
  | swap => intro j s; exact .swap
  | regroup => intro j s; exact .regroup
  | ungroup => intro j s; exact .ungroup
  | dropUnit => intro j s; exact .dropUnit
  | addUnit => intro j s; exact .addUnit
  | inFilled _ ih => intro j s; exact .inFilled (ih j s)
  | inOpened _ ih => intro j s; exact .inOpened (ih _ _)
  | inMergeLeft _ ih => intro j s; exact .inMergeLeft (ih j s)
  | inMergeRight _ ih => intro j s; exact .inMergeRight (ih j s)
  | inAppFunction _ ih => intro j s; exact .inAppFunction (ih j s)
  | inAppArgument _ ih => intro j s; exact .inAppArgument (ih j s)
  | inDefineValue _ ih => intro j s; exact .inDefineValue (ih _ _)
  | inDefineBody _ ih => intro j s; exact .inDefineBody (ih _ _)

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
  | filled label content ih => intro j s s' h; exact (ih j h).filled
  | opened label body ih => intro j s s' h; exact (ih _ (same_lift h 0)).opened
  | empty => intro j s s' h; exact .refl _
  | merge left right ihl ihr => intro j s s' h; exact (ihl j h).merge (ihr j h)
  | app f v ihf ihv => intro j s s' h; exact (ihf j h).app (ihv j h)
  | define v b ihv ihb =>
      intro j s s' h
      exact (ihv _ (same_lift h 0)).define (ihb _ (same_lift h 0))

theorem reds_drop_unit_function (f v : Raw) : Reds (.app (.merge f .empty) v) (.app f v) :=
  .step .distributeLeft (.step (.inMergeRight .nothingLeft) (.single .unitRight))

theorem reds_drop_unit_argument (label : String) (body v : Raw) :
    Reds (.app (.opened label body) (.merge v .empty)) (.app (.opened label body) v) :=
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
  | @inAppFunction f g v h ih =>
      intro t' r
      cases r with
      | meet =>
          cases h with
          | inOpened hb => exact .of_red_same .meet (.single (commaStep_subst hb 0 _))
          | addUnit => exact .of_reds ((reds_drop_unit_function _ _).trans (.single .meet))
      | miss hne =>
          cases h with
          | inOpened => exact .of_reds (.single (.miss hne))
          | addUnit =>
              exact .of_reds ((reds_drop_unit_function _ _).trans (.single (.miss hne)))
      | mapOnMap =>
          cases h with
          | inOpened => exact .of_reds (.single .mapOnMap)
          | addUnit => exact .of_reds ((reds_drop_unit_function _ _).trans (.single .mapOnMap))
      | nothingRight =>
          cases h with
          | inOpened => exact .of_reds (.single .nothingRight)
          | addUnit =>
              exact .of_reds ((reds_drop_unit_function _ _).trans (.single .nothingRight))
      | distributeRight =>
          cases h with
          | inOpened hb =>
              exact .of_red_same .distributeRight
                (Same.merge (.single (.inAppFunction (.inOpened hb)))
                  (.single (.inAppFunction (.inOpened hb))))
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
              exact .of_red_same .distributeLeft (.single (.inMergeLeft (.inAppFunction hm)))
          | inMergeRight hm =>
              exact .of_red_same .distributeLeft (.single (.inMergeRight (.inAppFunction hm)))
      | nothingLeft =>
          cases h with
          | addUnit =>
              exact .of_reds ((reds_drop_unit_function _ _).trans (.single .nothingLeft))
      | inAppFunction r => exact (ih _ r).map (Raw.app · v) .inAppFunction .inAppFunction
      | inAppArgument r => exact .of_red_same (.inAppArgument r) (.single (.inAppFunction h))
  | @inAppArgument f v d h ih =>
      intro t' r
      cases r with
      | @meet label body content =>
          cases h with
          | inFilled hc => exact .of_red_same .meet (same_subst body 0 (.single hc))
          | addUnit =>
              exact .of_reds ((reds_drop_unit_argument _ _ _).trans (.single .meet))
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
      | nothingRight =>
          cases h with
          | addUnit =>
              exact .of_reds ((reds_drop_unit_argument _ _ _).trans (.single .nothingRight))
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
                (.single (.inMergeLeft (.inAppArgument hm)))
          | inMergeRight hm =>
              exact .of_red_same .distributeRight
                (.single (.inMergeRight (.inAppArgument hm)))
      | distributeLeft =>
          exact .of_red_same .distributeLeft
            (Same.merge (.single (.inAppArgument h)) (.single (.inAppArgument h)))
      | nothingLeft => exact .of_reds (.single .nothingLeft)
      | inAppFunction r => exact .of_red_same (.inAppFunction r) (.single (.inAppArgument h))
      | inAppArgument r => exact (ih _ r).map (Raw.app f) .inAppArgument .inAppArgument
  | @inDefineValue v v' b h ih =>
      intro t' r
      cases r with
      | unfold =>
          exact .of_red_same .unfold (same_subst b 0 (Same.define (.single h) (.single h)))
      | inDefineValue r => exact (ih _ r).map (Raw.define · b) .inDefineValue .inDefineValue
      | inDefineBody r => exact .of_red_same (.inDefineBody r) (.single (.inDefineValue h))
  | @inDefineBody v b b' h ih =>
      intro t' r
      cases r with
      | unfold => exact .of_red_same .unfold (.single (commaStep_subst h 0 _))
      | inDefineValue r => exact .of_red_same (.inDefineValue r) (.single (.inDefineBody h))
      | inDefineBody r => exact (ih _ r).map (Raw.define v) .inDefineBody .inDefineBody

def Raw.applications : Raw → Nat
  | .filled _ content => content.applications
  | .opened _ body => body.applications
  | .merge left right => left.applications + right.applications
  | .app f v => f.applications + v.applications + 1
  | .define v b => v.applications + b.applications
  | _ => 0

theorem commaStep_applications {t u : Raw} (h : CommaStep t u) :
    t.applications = u.applications := by
  induction h <;> simp only [Raw.applications] at * <;> omega

theorem same_applications {t u : Raw} (h : Same t u) : t.applications = u.applications := by
  induction h with
  | refl => rfl
  | step s _ ih => exact (commaStep_applications s).trans ih

theorem not_same_simulation :
    ¬ ∀ t u t', Same t u → Red t t' → ∃ u', Reds u u' ∧ Same t' u' := by
  intro hall
  obtain ⟨u', hr, hs⟩ := hall
    (.app (.merge (.filled "x" .empty) .empty) (.filled "x" .empty))
    (.app (.filled "x" .empty) (.filled "x" .empty)) _
    (.single (.inAppFunction .dropUnit)) .distributeLeft
  cases hr with
  | refl =>
      have h := same_applications hs
      simp [Raw.applications] at h
  | step r _ =>
      cases r with
      | inAppFunction r =>
          cases r with
          | inFilled r => cases r
      | inAppArgument r =>
          cases r with
          | inFilled r => cases r

end Core
