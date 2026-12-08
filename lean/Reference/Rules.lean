import Reference.Reduce
import Reference.Subst

namespace Core

theorem step_fill (label : String) (body content : Raw) (hv : content.isValue = true)
    (hs : content ≠ .opened label body) :
    (Raw.meet (.opened label body) (.filled label content)).step = some (body.subst 0 content) := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue, Raw.apply, hv, hs]

theorem step_miss {label other : String} (body content : Raw) (h : other ≠ label)
    (hv : content.isValue = true) :
    (Raw.meet (.opened label body) (.filled other content)).step = some .empty := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue, Raw.apply, hv, h]

theorem step_fill_exchanged (label : String) (body content : Raw) (hv : content.isValue = true) :
    (Raw.meet (.filled label content) (.opened label body)).step = some (body.subst 0 content) := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue, Raw.apply, hv]

theorem step_miss_exchanged {label other : String} (body content : Raw) (h : other ≠ label)
    (hv : content.isValue = true) :
    (Raw.meet (.filled other content) (.opened label body)).step = some .empty := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue, Raw.apply, hv, h]

theorem step_distributeLeft (first second argument : Raw) (hf : first.isValue = true)
    (hs : second.isValue = true) (ha : argument.isValue = true) (hn : argument ≠ .empty) :
    (Raw.meet (.merge first second) argument).step =
      some (.merge (.meet first argument) (.meet second argument)) := by
  cases argument <;>
    simp_all [Raw.step, Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue, Raw.apply,
      Raw.isNamed]

theorem step_distributeRight (label : String) (body first second : Raw)
    (hf : first.isValue = true) (hs : second.isValue = true) :
    (Raw.meet (.opened label body) (.merge first second)).step =
      some (.merge (.meet (.opened label body) first) (.meet (.opened label body) second)) := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue, Raw.apply, hf, hs]

theorem stepIn_selfMeeting (inFunction : Bool) (label : String) (body : Raw) :
    (Raw.selfMeeting label body).stepIn inFunction = none := by
  simp [Raw.selfMeeting, Raw.stepIn, Raw.isSelfMeeting]

theorem step_selfMeeting_met (label : String) (body : Raw) {argument : Raw}
    (ha : argument.isValue = true) (hn : argument ≠ .empty) :
    (Raw.meet (Raw.selfMeeting label body) argument).step =
      some (.meet (body.subst 0 (.opened label body)) argument) := by
  simp [Raw.selfMeeting, Raw.step, Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue,
    Raw.unfoldsOn, Raw.unfolded, ha, hn]

theorem stepIn_selfMeeting_chooses (label : String) {body argument : Raw}
    (hc : (Raw.selfMeeting label body).choosesAtOnce = true) (ha : argument.isValue = true)
    (he : argument.isEntries = true) :
    (Raw.meet (Raw.selfMeeting label body) argument).stepIn true =
      some (.meet (body.subst 0 (.opened label body)) argument) := by
  have hn : argument ≠ .empty := by
    rintro rfl
    simp [Raw.isEntries] at he
  simp only [Raw.selfMeeting, Raw.choosesAtOnce] at hc ⊢
  simp [Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue, Raw.unfoldsOn, Raw.unfolded,
    Raw.choosesAtOnce, hc, ha, he, hn]

theorem stepIn_selfMeeting_name (label : String) (body : Raw) (n : Nat) :
    (Raw.meet (Raw.selfMeeting label body) (.name n)).stepIn true = none := by
  simp [Raw.selfMeeting, Raw.stepIn, Raw.fire, Raw.isSelfMeeting, Raw.isValue, Raw.unfoldsOn,
    Raw.isEntries]

theorem meeting (label : String) (body content : Raw) :
    Reds (.meet (.opened label body) (.filled label content)) (body.subst 0 content) :=
  .single .fill

theorem meeting_exchanged (label : String) (body content : Raw) :
    Reds (.meet (.filled label content) (.opened label body)) (body.subst 0 content) :=
  .single .fillExchanged

theorem missing {label other : String} (body content : Raw) (h : other ≠ label) :
    Reds (.meet (.opened label body) (.filled other content)) .empty :=
  .single (.miss h)

theorem missing_exchanged {label other : String} (body content : Raw) (h : other ≠ label) :
    Reds (.meet (.filled other content) (.opened label body)) .empty :=
  .single (.missExchanged h)

theorem map_on_map (label other : String) (body body' : Raw) :
    Reds (.meet (.opened label body) (.opened other body')) .empty :=
  .single .mapOnMap

theorem filled_on_filled (label other : String) (content content' : Raw) :
    Reds (.meet (.filled label content) (.filled other content')) .empty :=
  .single .filledOnFilled

theorem nothing_left (argument : Raw) : Reds (.meet .empty argument) .empty :=
  .single .nothingLeft

theorem nothing_right (left : Raw) : Reds (.meet left .empty) .empty :=
  .single .nothingRight

theorem choosing {label other : String} (body body' content : Raw) (h : other ≠ label) :
    Reds (.meet (.merge (.opened label body) (.opened other body')) (.filled label content))
      (body.subst 0 content) :=
  .step .distributeLeft
    (.step (.inMergeLeft .fill) (.step (.inMergeRight (.miss (Ne.symm h))) (.single .unitRight)))

theorem choosing_exchanged {label other : String} (body body' content : Raw) (h : other ≠ label) :
    Reds (.meet (.filled label content) (.merge (.opened label body) (.opened other body')))
      (body.subst 0 content) :=
  .step .distributeRight (.step (.inMergeLeft .fillExchanged)
    (.step (.inMergeRight (.missExchanged (Ne.symm h))) (.single .unitRight)))

theorem projecting {label other : String} (content content' : Raw) (h : other ≠ label) :
    Reds (.meet (.opened label (.name 0))
        (.merge (.filled label content) (.filled other content')))
      content := by
  refine .step .distributeRight (.step (.inMergeLeft .fill) ?_)
  simp only [Raw.subst, ite_true]
  exact .step (.inMergeRight (.miss h)) (.single .unitRight)

theorem projecting_exchanged {label other : String} (content content' : Raw) (h : other ≠ label) :
    Reds (.meet (.merge (.filled label content) (.filled other content'))
        (.opened label (.name 0)))
      content := by
  refine .step .distributeLeft (.step (.inMergeLeft .fillExchanged) ?_)
  simp only [Raw.subst, ite_true]
  exact .step (.inMergeRight (.missExchanged h)) (.single .unitRight)

theorem every_arm_every_entry {label other : String} (body body' content content' : Raw)
    (h : other ≠ label) :
    Reds (.meet (.merge (.opened label body) (.opened other body'))
        (.merge (.filled label content) (.filled other content')))
      (.merge (body.subst 0 content) (body'.subst 0 content')) := by
  refine .step .distributeLeft (.step (.inMergeLeft .distributeRight) ?_)
  refine .step (.inMergeLeft (.inMergeLeft .fill)) ?_
  refine .step (.inMergeLeft (.inMergeRight (.miss h))) ?_
  refine .step (.inMergeLeft .unitRight) ?_
  refine .step (.inMergeRight .distributeRight) ?_
  refine .step (.inMergeRight (.inMergeLeft (.miss (Ne.symm h)))) ?_
  refine .step (.inMergeRight (.inMergeRight .fill)) ?_
  exact .single (.inMergeRight .unitLeft)

theorem filled_meets_its_own_name (content : Raw) :
    Reds (.meet (.opened "Succ" (.filled "Succ" (.name 0))) (.filled "Succ" content))
      (.filled "Succ" content) := by
  have h := meeting "Succ" (.filled "Succ" (.name 0)) content
  simpa [Raw.subst] using h

theorem filled_holds_from_outside (content : Raw) :
    Reds (.meet (.opened "x" (.filled "y" (.name 0))) (.filled "x" content))
      (.filled "y" content) := by
  have h := meeting "x" (.filled "y" (.name 0)) content
  simpa [Raw.subst] using h

theorem selfMeeting_unfolds (label : String) (body : Raw) :
    Red (Raw.selfMeeting label body) (body.subst 0 (.opened label body)) :=
  .fill

def Raw.selfApplied : Raw := .meet (.name 0) (.filled "self" (.name 0))

def Raw.again : Raw :=
  .opened "step" (Raw.selfMeeting "self" (.meet (.name 1) (.filled "self" Raw.selfApplied)))

def Raw.fixed (map : Raw) : Raw :=
  Raw.selfMeeting "self" (.meet (map.lift 0) (.filled "self" Raw.selfApplied))

theorem again_lift (c : Nat) : Raw.again.lift c = Raw.again := by
  simp [Raw.again, Raw.selfApplied, Raw.selfMeeting, Raw.lift]

theorem again_subst (j : Nat) (s : Raw) : Raw.again.subst j s = Raw.again := by
  simp [Raw.again, Raw.selfApplied, Raw.selfMeeting, Raw.subst]

theorem fixed_lift (map : Raw) (c : Nat) : (Raw.fixed map).lift c = Raw.fixed (map.lift c) := by
  simp [Raw.fixed, Raw.selfApplied, selfMeeting_lift, Raw.lift, lift_lift map 0 c (Nat.zero_le c)]

theorem fixed_subst (map : Raw) (j : Nat) (s : Raw) :
    (Raw.fixed map).subst j s = Raw.fixed (map.subst j s) := by
  simp [Raw.fixed, Raw.selfApplied, selfMeeting_subst, Raw.subst,
    lift_subst_lo map 0 j s (Nat.zero_le j)]

theorem again_meet (map : Raw) : Red (.meet Raw.again (.filled "step" map)) (Raw.fixed map) := by
  have h := Red.fill (label := "step")
    (body := Raw.selfMeeting "self" (.meet (.name 1) (.filled "self" Raw.selfApplied)))
    (content := map)
  simpa [Raw.again, Raw.fixed, Raw.selfApplied, selfMeeting_subst, Raw.subst] using h

theorem fixed_unfolds (map : Raw) :
    Red (Raw.fixed map) (.meet map (.filled "self" (Raw.fixed map))) := by
  have h := selfMeeting_unfolds "self" (.meet (map.lift 0) (.filled "self" Raw.selfApplied))
  simpa [Raw.fixed, Raw.selfApplied, Raw.selfMeeting, Raw.subst, lift_subst_self] using h

theorem again_reds (map : Raw) :
    Reds (.meet Raw.again (.filled "step" map)) (.meet map (.filled "self" (Raw.fixed map))) :=
  .step (again_meet map) (.single (fixed_unfolds map))

theorem again_fixed_point (map : Raw) :
    ∃ c, Reds (.meet Raw.again (.filled "step" map)) c ∧
      Reds (.meet map (.filled "self" (.meet Raw.again (.filled "step" map)))) c :=
  ⟨.meet map (.filled "self" (Raw.fixed map)), again_reds map,
    .single (.inMeetRight (.inFilled (again_meet map)))⟩

def Raw.countDown : Raw :=
  .opened "self"
    (.merge (.opened "Zero" (.filled "Zero" .empty))
      (.opened "Succ" (.meet (.meet (.name 1) (.filled "self" (.name 1))) (.name 0))))

theorem countDown_one :
    Reds (.meet (.meet Raw.countDown (.filled "self" Raw.countDown))
        (.filled "Succ" (.filled "Zero" .empty)))
      (.filled "Zero" .empty) := by
  refine .step (.inMeetLeft .fill) ?_
  refine .step .distributeLeft (.step (.inMergeLeft (.miss (by decide))) ?_)
  refine .step (.inMergeRight .fill) (.step .unitLeft ?_)
  refine .step (.inMeetLeft .fill) ?_
  refine .step .distributeLeft (.step (.inMergeLeft .fill) ?_)
  exact .step (.inMergeRight (.miss (by decide))) (.single .unitRight)

def Raw.ones (head : Raw) : Raw :=
  Raw.fixed (.opened "self" (.merge (.filled "Head" (head.lift 0)) (.filled "Tail" (.name 0))))

theorem tail_of_ones (head : Raw) :
    Reds (.meet (.opened "Tail" (.name 0)) (Raw.ones head)) (Raw.ones head) := by
  refine .step (.inMeetRight (fixed_unfolds _)) ?_
  refine .step (.inMeetRight .fill) ?_
  simp only [Raw.subst, lift_subst_self, ite_true]
  refine .step .distributeRight (.step (.inMergeLeft (.miss (by decide))) ?_)
  refine .step (.inMergeRight .fill) (.step .unitLeft ?_)
  simp only [Raw.subst, ite_true, Raw.ones]
  exact .refl _

theorem red_lift {a b : Raw} (h : Red a b) : ∀ c, Red (a.lift c) (b.lift c) := by
  induction h with
  | fill =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .fill
  | miss hne => intro c; exact .miss hne
  | mapOnMap => intro c; exact .mapOnMap
  | fillExchanged =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _)]
      exact .fillExchanged
  | missExchanged hne => intro c; exact .missExchanged hne
  | filledOnFilled => intro c; exact .filledOnFilled
  | distributeLeft => intro c; exact .distributeLeft
  | distributeRight hn => intro c; exact .distributeRight (isNamed_lift hn c)
  | nothingLeft => intro c; exact .nothingLeft
  | nothingRight => intro c; exact .nothingRight
  | unitLeft => intro c; exact .unitLeft
  | unitRight => intro c; exact .unitRight
  | inFilled _ ih => intro c; exact .inFilled (ih _)
  | inOpened _ ih => intro c; exact .inOpened (ih _)
  | inMergeLeft _ ih => intro c; exact .inMergeLeft (ih c)
  | inMergeRight _ ih => intro c; exact .inMergeRight (ih c)
  | inMeetLeft _ ih => intro c; exact .inMeetLeft (ih c)
  | inMeetRight _ ih => intro c; exact .inMeetRight (ih c)

theorem reds_lift {a b : Raw} (h : Reds a b) (c : Nat) : Reds (a.lift c) (b.lift c) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (red_lift r c) ih

theorem runFinished_run (n : Nat) : ∀ (t r : Raw), t.runFinished n = some r →
    t.run n = r ∧ r.step = none := by
  induction n with
  | zero =>
      intro t r h
      cases hs : t.step <;> simp_all [Raw.runFinished, Raw.run]
  | succ n ih =>
      intro t r h
      cases hs : t.step with
      | none => simp_all [Raw.runFinished, Raw.run]
      | some t' => simp only [Raw.runFinished, Raw.run, hs] at h ⊢; exact ih t' r h

end Core
