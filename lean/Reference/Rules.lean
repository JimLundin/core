import Reference.Reduce
import Reference.Subst

namespace Core

theorem step_meet (label : String) (body content : Raw) (hv : content.isValue = true) :
    (Raw.app (.opened label body) (.filled label content)).step =
      some (body.subst 0 content) := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hv]

theorem step_miss {label other : String} (body content : Raw) (h : other ≠ label)
    (hv : content.isValue = true) :
    (Raw.app (.opened label body) (.filled other content)).step = some .empty := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hv, h]

theorem step_distributeLeft (first second argument : Raw) (hf : first.isValue = true)
    (hs : second.isValue = true) (ha : argument.isValue = true) :
    (Raw.app (.merge first second) argument).step =
      some (.merge (.app first argument) (.app second argument)) := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hf, hs, ha]

theorem step_distributeRight (label : String) (body first second : Raw)
    (hf : first.isValue = true) (hs : second.isValue = true) :
    (Raw.app (.opened label body) (.merge first second)).step =
      some (.merge (.app (.opened label body) first) (.app (.opened label body) second)) := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hf, hs]

theorem meeting (label : String) (body content : Raw) :
    Reds (.app (.opened label body) (.filled label content)) (body.subst 0 content) :=
  .single .meet

theorem missing {label other : String} (body content : Raw) (h : other ≠ label) :
    Reds (.app (.opened label body) (.filled other content)) .empty :=
  .single (.miss h)

theorem choosing {label other : String} (body body' content : Raw) (h : other ≠ label) :
    Reds (.app (.merge (.opened label body) (.opened other body')) (.filled label content))
      (body.subst 0 content) :=
  .step .distributeLeft
    (.step (.inMergeLeft .meet) (.step (.inMergeRight (.miss (Ne.symm h))) (.single .unitRight)))

theorem projecting {label other : String} (content content' : Raw) (h : other ≠ label) :
    Reds (.app (.opened label (.name 0)) (.merge (.filled label content) (.filled other content')))
      content := by
  refine .step .distributeRight (.step (.inMergeLeft .meet) ?_)
  simp only [Raw.subst, ite_true]
  exact .step (.inMergeRight (.miss h)) (.single .unitRight)

theorem every_arm_every_entry {label other : String} (body body' content content' : Raw)
    (h : other ≠ label) :
    Reds (.app (.merge (.opened label body) (.opened other body'))
        (.merge (.filled label content) (.filled other content')))
      (.merge (body.subst 0 content) (body'.subst 0 content')) := by
  refine .step .distributeLeft (.step (.inMergeLeft .distributeRight) ?_)
  refine .step (.inMergeLeft (.inMergeLeft .meet)) ?_
  refine .step (.inMergeLeft (.inMergeRight (.miss h))) ?_
  refine .step (.inMergeLeft .unitRight) ?_
  refine .step (.inMergeRight .distributeRight) ?_
  refine .step (.inMergeRight (.inMergeLeft (.miss (Ne.symm h)))) ?_
  refine .step (.inMergeRight (.inMergeRight .meet)) ?_
  exact .single (.inMergeRight .unitLeft)

theorem nothing_left (argument : Raw) : Reds (.app .empty argument) .empty :=
  .single .nothingLeft

theorem nothing_right (label : String) (body : Raw) :
    Reds (.app (.opened label body) .empty) .empty :=
  .single .nothingRight

theorem map_on_map (label other : String) (body body' : Raw) :
    Reds (.app (.opened label body) (.opened other body')) .empty :=
  .single .mapOnMap

theorem step_define (v b : Raw) (hv : v.isValue = true) :
    (Raw.define v b).step = some (b.subst 0 (.define v v)) := by
  simp [Raw.step, Raw.stepIn, Raw.unfolds, hv]

theorem step_app_define (v w u : Raw) (hv : v.isValue = true) (hu : u.isValue = true) :
    (Raw.app (.define v w) u).step = some (.app (w.subst 0 (.define v v)) u) := by
  simp [Raw.step, Raw.stepIn, Raw.unfoldsOn, Raw.unfolds, hv, hu]

theorem stepIn_app_define_chooses {v : Raw} (w u : Raw) (hv : v.isValue = true)
    (hu : u.isValue = true) (hc : v.choosesOn u = true) :
    (Raw.app (.define v w) u).stepIn true = some (.app (w.subst 0 (.define v v)) u) := by
  simp [Raw.stepIn, Raw.unfoldsOn, hv, hu, hc]

theorem stepIn_app_define_name {v : Raw} (w : Raw) (n : Nat) (hv : v.isValue = true)
    (h : v.mentions 0 = true) : (Raw.app (.define v w) (.name n)).stepIn true = none := by
  simp [Raw.stepIn, Raw.unfoldsOn, Raw.unfolds, Raw.choosesOn, Raw.isEntries, hv, h]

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
