import Reference.Confluence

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
  | filled label content ih => intro j s s' h; exact (ih j h).filled
  | opened label body ih => intro j s s' h; exact (ih _ (same_lift h 0)).opened
  | empty => intro j s s' h; exact .refl _
  | merge left right ihl ihr => intro j s s' h; exact (ihl j h).merge (ihr j h)
  | meet left right ihl ihr => intro j s s' h; exact (ihl j h).meet (ihr j h)

theorem same_subst_left {t t' : Raw} (h : Same t t') (j : Nat) (s : Raw) :
    Same (t.subst j s) (t'.subst j s) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (commaStep_subst r j s) ih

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

def Raw.topMeetings : Raw → Nat
  | .merge left right => left.topMeetings + right.topMeetings
  | .meet _ _ => 1
  | _ => 0

def Raw.leftMeetings : Raw → Nat
  | .filled _ content => content.leftMeetings
  | .opened _ body => body.leftMeetings
  | .merge left right => left.leftMeetings + right.leftMeetings
  | .meet left right => left.leftMeetings + right.leftMeetings + left.topMeetings
  | _ => 0

theorem commaStep_topMeetings {t u : Raw} (h : CommaStep t u) :
    t.topMeetings = u.topMeetings := by
  induction h <;> simp only [Raw.topMeetings] at * <;> omega

theorem commaStep_leftMeetings {t u : Raw} (h : CommaStep t u) :
    t.leftMeetings = u.leftMeetings := by
  induction h with
  | inMeetLeft h ih =>
      simp only [Raw.leftMeetings]
      rw [ih, commaStep_topMeetings h]
  | _ => simp only [Raw.leftMeetings] at *; omega

theorem same_leftMeetings {t u : Raw} (h : Same t u) : t.leftMeetings = u.leftMeetings := by
  induction h with
  | refl => rfl
  | step s _ ih => exact (commaStep_leftMeetings s).trans ih

def Raw.isNames : Raw → Bool
  | .opened _ _ => true
  | .filled _ _ => true
  | .empty => true
  | .merge left right => left.isNames && right.isNames
  | _ => false

theorem Same.exchange (first second third fourth : Raw) :
    Same (.merge (.merge first second) (.merge third fourth))
      (.merge (.merge first third) (.merge second fourth)) :=
  (Same.single .ungroup).trans <| (Same.single (.inMergeRight .regroup)).trans <|
    (Same.single (.inMergeRight (.inMergeLeft .swap))).trans <|
      (Same.single (.inMergeRight .ungroup)).trans (.single .regroup)

theorem same_empty_units : Same .empty (.merge .empty .empty) := (Same.unit .empty).symm

theorem spread_merge_same (first second right : Raw) :
    Same ((Raw.merge first second).spread right)
      (.merge (first.spread right) (second.spread right)) := by
  cases hu : (Raw.merge first second).isUnits
  · cases hv : right.isUnits
    · simp only [Raw.spread, hu, hv, Bool.or_self, Bool.false_eq_true, ite_false]
      exact .refl _
    · rw [spread_units_right _ hv, spread_units_right _ hv, spread_units_right _ hv]
      exact same_empty_units
  · simp only [Raw.isUnits, Bool.and_eq_true] at hu
    rw [spread_units_left (by simp [Raw.isUnits, hu]), spread_units_left hu.1,
      spread_units_left hu.2]
    exact same_empty_units

theorem spreadRight_merge_same (left first second : Raw) :
    Same (left.spreadRight (.merge first second))
      (.merge (left.spreadRight first) (left.spreadRight second)) := by
  cases hu : (Raw.merge first second).isUnits
  · rw [spreadRight_merge _ _ _ hu]
    exact .refl _
  · rw [spreadRight_units hu]
    simp only [Raw.isUnits, Bool.and_eq_true] at hu
    rw [spreadRight_units hu.1, spreadRight_units hu.2]
    exact same_empty_units

theorem spread_split {left : Raw} (h : left.isNames = true) (first second : Raw) :
    Same (left.spread (.merge first second))
      (.merge (left.spread first) (left.spread second)) := by
  induction left with
  | empty =>
      simp only [Raw.spread]
      exact same_empty_units
  | opened label body =>
      simp only [spread_named (left := .opened label body) rfl]
      exact spreadRight_merge_same _ _ _
  | filled label content =>
      simp only [spread_named (left := .filled label content) rfl]
      exact spreadRight_merge_same _ _ _
  | merge left₁ left₂ ihl ihr =>
      simp only [Raw.isNames, Bool.and_eq_true] at h
      refine (spread_merge_same _ _ _).trans ?_
      refine (Same.merge (ihl h.1) (ihr h.2)).trans ?_
      refine (Same.exchange _ _ _ _).trans ?_
      exact Same.merge (spread_merge_same _ _ _).symm (spread_merge_same _ _ _).symm
  | _ => simp [Raw.isNames] at h

theorem contracted_symmetric {left right : Raw} (hl : left.isNamed = true)
    (hr : right.isNamed = true) : Raw.contracted left right = Raw.contracted right left := by
  cases left <;> simp [Raw.isNamed] at hl <;> cases right <;> simp [Raw.isNamed] at hr <;>
    simp [Raw.contracted]

theorem spread_symmetric {left : Raw} (hl : left.isNames = true) :
    ∀ {right : Raw}, right.isNames = true → Same (left.spread right) (right.spread left) := by
  have named : ∀ {left : Raw}, left.isNamed = true → ∀ {right : Raw}, right.isNames = true →
      Same (left.spread right) (right.spread left) := by
    intro left hn right hr
    induction right with
    | empty =>
        rw [spread_units_right _ rfl]
        exact .refl _
    | merge right₁ right₂ ihl ihr =>
        simp only [Raw.isNames, Bool.and_eq_true] at hr
        refine (spread_split (by cases left <;> simp_all [Raw.isNamed, Raw.isNames]) _ _).trans ?_
        exact (Same.merge (ihl hr.1) (ihr hr.2)).trans (spread_merge_same _ _ _).symm
    | opened label body =>
        rw [spread_named hn, spread_named rfl, spreadRight_named _ rfl, spreadRight_named _ hn,
          contracted_symmetric hn rfl]
        exact .refl _
    | filled label content =>
        rw [spread_named hn, spread_named rfl, spreadRight_named _ rfl, spreadRight_named _ hn,
          contracted_symmetric hn rfl]
        exact .refl _
    | _ => simp [Raw.isNames] at hr
  induction left with
  | empty =>
      intro right hr
      rw [spread_units_right right (right := .empty) rfl]
      exact .refl _
  | merge left₁ left₂ ihl ihr =>
      intro right hr
      simp only [Raw.isNames, Bool.and_eq_true] at hl
      refine (spread_merge_same _ _ _).trans ?_
      exact (Same.merge (ihl hl.1 hr) (ihr hl.2 hr)).trans (spread_split hr _ _).symm
  | opened label body => intro right hr; exact named rfl hr
  | filled label content => intro right hr; exact named rfl hr
  | _ => simp [Raw.isNames] at hl

theorem meet_symmetric {left left' right right' : Raw} (hl : Reds left left')
    (hr : Reds right right') (nl : left'.isNames = true) (nr : right'.isNames = true) :
    ∃ a b, Reds (.meet left right) a ∧ Reds (.meet right left) b ∧ Same a b :=
  ⟨left'.spread right', right'.spread left',
    (Reds.meet hl hr).trans (spread_reds (spread_spread _ _)),
    (Reds.meet hr hl).trans (spread_reds (spread_spread _ _)), spread_symmetric nl nr⟩

theorem not_meet_symmetric :
    ¬ ∀ left right : Raw,
      ∃ a b, Reds (.meet left right) a ∧ Reds (.meet right left) b ∧ Same a b := by
  intro hall
  have inert : ∀ t, Red (.meet (.name 0) (.filled "x" (.name 0))) t → False := by
    intro t r
    cases r with
    | inMeetLeft r => cases r
    | inMeetRight r =>
        cases r with
        | inFilled r => cases r
  have looping : ∀ t, Red (Raw.selfMeeting "x" (.meet (.name 0) (.filled "x" (.name 0)))) t →
      t = Raw.selfMeeting "x" (.meet (.name 0) (.filled "x" (.name 0))) := by
    intro t r
    cases r with
    | fill => simp [Raw.selfMeeting, Raw.subst]
    | miss hne => exact absurd rfl hne
    | inMeetLeft r =>
        cases r with
        | inOpened r => exact (inert _ r).elim
    | inMeetRight r =>
        cases r with
        | inFilled r =>
            cases r with
            | inOpened r => exact (inert _ r).elim
  have stays : ∀ s a, Reds s a →
      (s = .meet (Raw.selfMeeting "x" (.meet (.name 0) (.filled "x" (.name 0))))
          (.filled "y" .empty) ∨
        s = .meet (.filled "y" .empty)
          (Raw.selfMeeting "x" (.meet (.name 0) (.filled "x" (.name 0))))) →
      a = s := by
    intro s a h
    induction h with
    | refl => intro _; rfl
    | step r _ ih =>
        intro hs
        rcases hs with rfl | rfl
        · cases r with
          | inMeetLeft r =>
              rw [looping _ r] at ih
              exact ih (.inl rfl)
          | inMeetRight r =>
              cases r with
              | inFilled r => cases r
        · cases r with
          | inMeetLeft r =>
              cases r with
              | inFilled r => cases r
          | inMeetRight r =>
              rw [looping _ r] at ih
              exact ih (.inr rfl)
  obtain ⟨a, b, ha, hb, hs⟩ := hall
    (Raw.selfMeeting "x" (.meet (.name 0) (.filled "x" (.name 0)))) (.filled "y" .empty)
  rw [stays _ _ ha (.inl rfl), stays _ _ hb (.inr rfl)] at hs
  have h := same_leftMeetings hs
  simp [Raw.leftMeetings, Raw.topMeetings, Raw.selfMeeting] at h

theorem commaStep_isUnits {t u : Raw} (h : CommaStep t u) : t.isUnits = u.isUnits := by
  induction h <;> simp_all [Raw.isUnits, Bool.and_comm, Bool.and_assoc]

theorem same_isUnits {t u : Raw} (h : Same t u) : t.isUnits = u.isUnits := by
  induction h with
  | refl => rfl
  | step s _ ih => exact (commaStep_isUnits s).trans ih

theorem same_joined (left right : Raw) : Same (Raw.joined left right) (.merge left right) := by
  unfold Raw.joined
  split
  · rename_i h
    subst h
    exact (Same.unit _).symm
  · split
    · rename_i h
      subst h
      exact (Same.unit _).symm.trans (.swap _ _)
    · exact .refl _

theorem same_comma_map (F : Raw → Raw)
    (merge : ∀ left right, Same (F (.merge left right)) (.merge (F left) (F right)))
    (empty : Same (F .empty) .empty)
    (filled : ∀ {label content content'}, CommaStep content content' →
      Same (F content) (F content') → Same (F (.filled label content)) (F (.filled label content')))
    (opened : ∀ {label body body'}, CommaStep body body' →
      Same (F body) (F body') → Same (F (.opened label body)) (F (.opened label body')))
    (meetLeft : ∀ {left left' right}, CommaStep left left' →
      Same (F left) (F left') → Same (F (.meet left right)) (F (.meet left' right)))
    (meetRight : ∀ {left right right'}, CommaStep right right' →
      Same (F right) (F right') → Same (F (.meet left right)) (F (.meet left right'))) :
    ∀ {t u : Raw}, Same t u → Same (F t) (F u) := by
  have step : ∀ {t u : Raw}, CommaStep t u → Same (F t) (F u) := by
    intro t u h
    induction h with
    | swap => exact (merge _ _).trans ((Same.swap _ _).trans (merge _ _).symm)
    | regroup =>
        refine (merge _ _).trans ((Same.merge (.refl _) (merge _ _)).trans ?_)
        refine (Same.regroup _ _ _).trans ?_
        exact (Same.merge (merge _ _).symm (.refl _)).trans (merge _ _).symm
    | ungroup =>
        refine (merge _ _).trans ((Same.merge (merge _ _) (.refl _)).trans ?_)
        refine (Same.regroup _ _ _).symm.trans ?_
        exact (Same.merge (.refl _) (merge _ _).symm).trans (merge _ _).symm
    | dropUnit =>
        exact (merge _ _).trans ((Same.merge (.refl _) empty).trans (Same.unit _))
    | addUnit =>
        exact (Same.unit _).symm.trans ((Same.merge (.refl _) empty.symm).trans (merge _ _).symm)
    | inFilled h ih => exact filled h ih
    | inOpened h ih => exact opened h ih
    | inMergeLeft _ ih =>
        exact (merge _ _).trans ((Same.merge ih (.refl _)).trans (merge _ _).symm)
    | inMergeRight _ ih =>
        exact (merge _ _).trans ((Same.merge (.refl _) ih).trans (merge _ _).symm)
    | inMeetLeft h ih => exact meetLeft h ih
    | inMeetRight h ih => exact meetRight h ih
  intro t u h
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact (step s).trans ih

theorem same_spread_meet {f f' v v' : Raw} (hs : Same (.meet f v) (.meet f' v')) (right : Raw) :
    Same ((Raw.meet f v).spread right) ((Raw.meet f' v').spread right) := by
  simp only [Raw.spread]
  split
  · exact .refl _
  · exact hs.meet (.refl _)

theorem same_spreadRight_left {left left' : Raw}
    (contracted : ∀ {right : Raw}, right.isNamed = true →
      Same (Raw.contracted left right) (Raw.contracted left' right))
    (hs : Same left left') (right : Raw) :
    Same (left.spreadRight right) (left'.spreadRight right) := by
  induction right with
  | merge first second ihf ihs =>
      exact (spreadRight_merge_same _ _ _).trans
        ((Same.merge ihf ihs).trans (spreadRight_merge_same _ _ _).symm)
  | empty => exact .refl _
  | opened label body =>
      rw [spreadRight_named _ rfl, spreadRight_named _ rfl]
      exact contracted rfl
  | filled label content =>
      rw [spreadRight_named _ rfl, spreadRight_named _ rfl]
      exact contracted rfl
  | name n =>
      rw [show left.spreadRight (.name n) = Raw.contracted left (.name n) from rfl,
        show left'.spreadRight (.name n) = Raw.contracted left' (.name n) from rfl,
        contracted_not_named _ rfl, contracted_not_named _ rfl]
      exact hs.meet (.refl _)
  | meet f v =>
      rw [show left.spreadRight (.meet f v) = Raw.contracted left (.meet f v) from rfl,
        show left'.spreadRight (.meet f v) = Raw.contracted left' (.meet f v) from rfl,
        contracted_not_named _ rfl, contracted_not_named _ rfl]
      exact hs.meet (.refl _)

theorem same_spread_left {left left' : Raw} (h : Same left left') (right : Raw) :
    Same (left.spread right) (left'.spread right) := by
  refine same_comma_map (·.spread right) (fun _ _ ↦ spread_merge_same _ _ _) (.refl _)
    ?_ ?_ ?_ ?_ h
  · intro label content content' hc _
    simp only [spread_named (left := .filled label _) rfl]
    refine same_spreadRight_left ?_ (.single (.inFilled hc)) right
    intro other hr
    cases other <;> simp [Raw.isNamed] at hr <;> simp only [Raw.contracted] <;> (try split) <;>
      first | exact .refl _ | exact same_subst _ 0 (.single hc)
  · intro label body body' hb _
    simp only [spread_named (left := .opened label _) rfl]
    refine same_spreadRight_left ?_ (.single (.inOpened hb)) right
    intro other hr
    cases other <;> simp [Raw.isNamed] at hr <;> simp only [Raw.contracted] <;> (try split) <;>
      first | exact .refl _ | exact .single (commaStep_subst hb 0 _)
  · intro left left' right' h _
    exact same_spread_meet (.single (.inMeetLeft h)) right
  · intro left right' right'' h _
    exact same_spread_meet (.single (.inMeetRight h)) right

theorem same_spreadRight_right {left : Raw} (hn : left.isNamed = true) {right right' : Raw}
    (h : Same right right') : Same (left.spreadRight right) (left.spreadRight right') := by
  refine same_comma_map left.spreadRight (fun _ _ ↦ spreadRight_merge_same _ _ _) (.refl _)
    ?_ ?_ ?_ ?_ h
  · intro label content content' hc _
    rw [spreadRight_named _ rfl, spreadRight_named _ rfl]
    cases left <;> simp [Raw.isNamed] at hn <;> simp only [Raw.contracted] <;> (try split) <;>
      first | exact .refl _ | exact same_subst _ 0 (.single hc)
  · intro label body body' hb _
    rw [spreadRight_named _ rfl, spreadRight_named _ rfl]
    cases left <;> simp [Raw.isNamed] at hn <;> simp only [Raw.contracted] <;> (try split) <;>
      first | exact .refl _ | exact .single (commaStep_subst hb 0 _)
  · intro f f' v h _
    rw [show left.spreadRight (.meet f v) = Raw.contracted left (.meet f v) from rfl,
      show left.spreadRight (.meet f' v) = Raw.contracted left (.meet f' v) from rfl,
      contracted_not_named _ rfl, contracted_not_named _ rfl]
    exact Same.meet (.refl _) (.single (.inMeetLeft h))
  · intro f v v' h _
    rw [show left.spreadRight (.meet f v) = Raw.contracted left (.meet f v) from rfl,
      show left.spreadRight (.meet f v') = Raw.contracted left (.meet f v') from rfl,
      contracted_not_named _ rfl, contracted_not_named _ rfl]
    exact Same.meet (.refl _) (.single (.inMeetRight h))

theorem same_spread_right (left : Raw) {right right' : Raw} (h : Same right right') :
    Same (left.spread right) (left.spread right') := by
  induction left with
  | merge first second ihf ihs =>
      exact (spread_merge_same _ _ _).trans
        ((Same.merge ihf ihs).trans (spread_merge_same _ _ _).symm)
  | empty => exact .refl _
  | opened label body =>
      rw [spread_named rfl, spread_named rfl]
      exact same_spreadRight_right rfl h
  | filled label content =>
      rw [spread_named rfl, spread_named rfl]
      exact same_spreadRight_right rfl h
  | name n =>
      simp only [Raw.spread, same_isUnits h]
      split
      · exact .refl _
      · exact Same.meet (.refl _) h
  | meet f v =>
      simp only [Raw.spread, same_isUnits h]
      split
      · exact .refl _
      · exact Same.meet (.refl _) h

theorem same_dev {t u : Raw} (h : Same t u) : Same t.dev u.dev := by
  refine same_comma_map Raw.dev (fun _ _ ↦ same_joined _ _) (.refl _) ?_ ?_ ?_ ?_ h
  · intro label content content' _ ih
    exact ih.filled
  · intro label body body' _ ih
    exact ih.opened
  · intro left left' right _ ih
    exact same_spread_left ih _
  · intro left right right' _ ih
    exact same_spread_right _ ih

def Raw.developed : Nat → Raw → Raw
  | 0, t => t
  | n + 1, t => Raw.developed n t.dev

theorem developed_add (m n : Nat) (t : Raw) :
    Raw.developed (m + n) t = Raw.developed m (Raw.developed n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih t.dev

theorem par_developed (n : Nat) {a b : Raw} (h : Par a b) :
    Par (Raw.developed n a) (Raw.developed n b) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (par_dev (par_dev h))

theorem reds_developed (n : Nat) (t : Raw) : Reds t (Raw.developed n t) := by
  induction n generalizing t with
  | zero => exact .refl _
  | succ n ih => exact (par_reds (par_dev (par_refl t))).trans (ih t.dev)

theorem same_developed (n : Nat) {t u : Raw} (h : Same t u) :
    Same (Raw.developed n t) (Raw.developed n u) := by
  induction n generalizing t u with
  | zero => exact h
  | succ n ih => exact ih (same_dev h)

theorem reds_to_developed {t t' : Raw} (h : Reds t t') : ∃ n, Reds t' (Raw.developed n t) := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | step r _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, hn.trans (par_reds (par_developed n (par_dev (red_par r))))⟩

theorem same_joinable {t u t' u' : Raw} (h : Same t u) (ht : Reds t t') (hu : Reds u u') :
    ∃ t'' u'', Reds t' t'' ∧ Reds u' u'' ∧ Same t'' u'' := by
  obtain ⟨n, hn⟩ := reds_to_developed ht
  obtain ⟨m, hm⟩ := reds_to_developed hu
  refine ⟨Raw.developed (m + n) t, Raw.developed (m + n) u, ?_, ?_, same_developed _ h⟩
  · rw [developed_add]
    exact hn.trans (reds_developed m _)
  · rw [Nat.add_comm, developed_add]
    exact hm.trans (reds_developed n _)

end Core
