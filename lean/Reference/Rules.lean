import Reference.Reduce
import Reference.Subst

namespace Core

theorem step_fill (label : String) (body content : Raw) (hv : content.isValue = true) :
    (Raw.meet (.opened label body) (.filled label content)).step =
      some (body.subst 0 (Raw.unrolled label content)) := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isValue, Raw.apply, Raw.unrolls, hv]

theorem step_miss {label other : String} (body content : Raw) (h : other ≠ label)
    (hv : content.isValue = true) :
    (Raw.meet (.opened label body) (.filled other content)).step = some .empty := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isValue, Raw.apply, Raw.unrolls, hv, h]

theorem step_fill_exchanged (label : String) (body content : Raw) (hv : content.isValue = true) :
    (Raw.meet (.filled label content) (.opened label body)).step =
      some (body.subst 0 (Raw.unrolled label content)) := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isValue, Raw.apply, Raw.unrolls, hv]

theorem step_miss_exchanged {label other : String} (body content : Raw) (h : other ≠ label)
    (hv : content.isValue = true) :
    (Raw.meet (.filled other content) (.opened label body)).step = some .empty := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isValue, Raw.apply, Raw.unrolls, hv, h]

theorem step_distributeLeft (first second argument : Raw) (hf : first.isValue = true)
    (hs : second.isValue = true) (ha : argument.isValue = true) (hn : argument ≠ .empty) :
    (Raw.meet (.merge first second) argument).step =
      some (.merge (.meet first argument) (.meet second argument)) := by
  cases argument <;> simp_all [Raw.step, Raw.stepIn, Raw.fire, Raw.isValue, Raw.apply]

theorem step_distributeRight (label : String) (body first second : Raw)
    (hf : first.isValue = true) (hs : second.isValue = true) :
    (Raw.meet (.opened label body) (.merge first second)).step =
      some (.merge (.meet (.opened label body) first) (.meet (.opened label body) second)) := by
  simp [Raw.step, Raw.stepIn, Raw.fire, Raw.isValue, Raw.apply, hf, hs]

theorem step_held (label : String) (content : Raw) (hv : content.isValue = true) :
    (Raw.held label content).step = some (Raw.unrolled label content) := by
  simpa [Raw.held, Raw.subst] using step_fill label (.name 0) content hv

theorem stepIn_held_chooses (label : String) {content argument : Raw}
    (hs : content.refersToItself = true) (hv : content.isValue = true)
    (ha : argument.isValue = true) (hc : content.choosesOn argument = true) :
    (Raw.meet (Raw.held label content) argument).stepIn true =
      some (.meet (Raw.unrolled label content) argument) := by
  simp [Raw.held, Raw.stepIn, Raw.fire, Raw.isValue, Raw.subst, hs, hv, ha, hc]

theorem stepIn_held_name (label : String) {content : Raw} (n : Nat)
    (hs : content.refersToItself = true) (hv : content.isValue = true)
    (hn : content.stepIn true = none) :
    (Raw.meet (Raw.held label content) (.name n)).stepIn true = none := by
  simp [Raw.held, Raw.stepIn, Raw.fire, Raw.isValue, Raw.apply, Raw.choosesOn, Raw.isEntries,
    Raw.unrolls, hs, hv, hn]

theorem meeting (label : String) (body content : Raw) :
    Reds (.meet (.opened label body) (.filled label content))
      (body.subst 0 (Raw.unrolled label content)) :=
  .single .fill

theorem meeting_exchanged (label : String) (body content : Raw) :
    Reds (.meet (.filled label content) (.opened label body))
      (body.subst 0 (Raw.unrolled label content)) :=
  .single .fillExchanged

theorem meeting_without_itself (label : String) (body value : Raw) :
    Reds (.meet (.opened label body) (.filled label (value.lift 0))) (body.subst 0 value) := by
  have h := meeting label body (value.lift 0)
  rwa [Raw.unrolled, lift_subst_self] at h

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
      (body.subst 0 (Raw.unrolled label content)) :=
  .step .distributeLeft
    (.step (.inMergeLeft .fill) (.step (.inMergeRight (.miss (Ne.symm h))) (.single .unitRight)))

theorem choosing_exchanged {label other : String} (body body' content : Raw) (h : other ≠ label) :
    Reds (.meet (.filled label content) (.merge (.opened label body) (.opened other body')))
      (body.subst 0 (Raw.unrolled label content)) :=
  .step .distributeRight (.step (.inMergeLeft .fillExchanged)
    (.step (.inMergeRight (.missExchanged (Ne.symm h))) (.single .unitRight)))

theorem projecting {label other : String} (content content' : Raw) (h : other ≠ label) :
    Reds (.meet (.opened label (.name 0))
        (.merge (.filled label content) (.filled other content')))
      (Raw.unrolled label content) := by
  refine .step .distributeRight (.step (.inMergeLeft .fill) ?_)
  simp only [Raw.subst, ite_true]
  exact .step (.inMergeRight (.miss h)) (.single .unitRight)

theorem projecting_exchanged {label other : String} (content content' : Raw) (h : other ≠ label) :
    Reds (.meet (.merge (.filled label content) (.filled other content'))
        (.opened label (.name 0)))
      (Raw.unrolled label content) := by
  refine .step .distributeLeft (.step (.inMergeLeft .fillExchanged) ?_)
  simp only [Raw.subst, ite_true]
  exact .step (.inMergeRight (.missExchanged h)) (.single .unitRight)

theorem every_arm_every_entry {label other : String} (body body' content content' : Raw)
    (h : other ≠ label) :
    Reds (.meet (.merge (.opened label body) (.opened other body'))
        (.merge (.filled label content) (.filled other content')))
      (.merge (body.subst 0 (Raw.unrolled label content))
        (body'.subst 0 (Raw.unrolled other content'))) := by
  refine .step .distributeLeft (.step (.inMergeLeft .distributeRight) ?_)
  refine .step (.inMergeLeft (.inMergeLeft .fill)) ?_
  refine .step (.inMergeLeft (.inMergeRight (.miss h))) ?_
  refine .step (.inMergeLeft .unitRight) ?_
  refine .step (.inMergeRight .distributeRight) ?_
  refine .step (.inMergeRight (.inMergeLeft (.miss (Ne.symm h)))) ?_
  refine .step (.inMergeRight (.inMergeRight .fill)) ?_
  exact .single (.inMergeRight .unitLeft)

theorem unrolling (label : String) (content : Raw) :
    Reds (Raw.held label content) (Raw.unrolled label content) := by
  simpa [Raw.held, Raw.subst] using meeting label (.name 0) content

theorem tail_of_ones (head : Raw) :
    Reds (.meet (.opened "Ones" (.meet (.opened "Tail" (.name 0)) (.name 0)))
        (.filled "Ones" (.merge (.filled "Head" ((head.lift 0).lift 0))
          (.filled "Tail" (.name 1)))))
      (Raw.unrolled "Ones" (.merge (.filled "Head" ((head.lift 0).lift 0))
        (.filled "Tail" (.name 1)))) := by
  refine .step .fill ?_
  simp only [Raw.subst, Raw.unrolled, ite_true]
  refine .step .distributeRight (.step (.inMergeLeft (.miss (by decide))) ?_)
  refine .step (.inMergeRight .fill) (.step .unitLeft ?_)
  simp only [Raw.unrolled, lift_subst_self]
  exact unrolling _ _

theorem red_lift {a b : Raw} (h : Red a b) : ∀ c, Red (a.lift c) (b.lift c) := by
  induction h with
  | fill =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _), unrolled_lift]
      exact .fill
  | miss hne => intro c; exact .miss hne
  | mapOnMap => intro c; exact .mapOnMap
  | fillExchanged =>
      intro c
      rw [lift_subst_hi _ 0 c _ (Nat.zero_le _), unrolled_lift]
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
