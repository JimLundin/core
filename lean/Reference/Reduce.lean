import Reference.Interp

namespace Core

inductive Red : Raw → Raw → Prop where
  | fill {label : String} {body content : Raw} :
      Red (.meet (.opened label body) (.filled label content))
        (body.subst 0 (Raw.unrolled label content))
  | miss {label other : String} {body content : Raw} : other ≠ label →
      Red (.meet (.opened label body) (.filled other content)) .empty
  | mapOnMap {label other : String} {body body' : Raw} :
      Red (.meet (.opened label body) (.opened other body')) .empty
  | filledLeft {label : String} {content argument : Raw} :
      Red (.meet (.filled label content) argument) .empty
  | distributeLeft {first second argument : Raw} :
      Red (.meet (.merge first second) argument)
        (.merge (.meet first argument) (.meet second argument))
  | distributeRight {label : String} {body first second : Raw} :
      Red (.meet (.opened label body) (.merge first second))
        (.merge (.meet (.opened label body) first) (.meet (.opened label body) second))
  | nothingLeft {argument : Raw} : Red (.meet .empty argument) .empty
  | nothingRight {left : Raw} : Red (.meet left .empty) .empty
  | unitLeft {right : Raw} : Red (.merge .empty right) right
  | unitRight {left : Raw} : Red (.merge left .empty) left
  | inFilled {label : String} {content content' : Raw} : Red content content' →
      Red (.filled label content) (.filled label content')
  | inOpened {label : String} {body body' : Raw} : Red body body' →
      Red (.opened label body) (.opened label body')
  | inMergeLeft {left left' right : Raw} : Red left left' →
      Red (.merge left right) (.merge left' right)
  | inMergeRight {left right right' : Raw} : Red right right' →
      Red (.merge left right) (.merge left right')
  | inMeetLeft {left left' right : Raw} : Red left left' →
      Red (.meet left right) (.meet left' right)
  | inMeetRight {left right right' : Raw} : Red right right' →
      Red (.meet left right) (.meet left right')

theorem apply_sound {left right result : Raw} (h : Raw.apply left right = some result) :
    Red (.meet left right) result := by
  unfold Raw.apply at h
  split at h
  · cases h
    exact .nothingRight
  · split at h
    · rename_i he
      cases h
      subst he
      exact .fill
    · rename_i he
      cases h
      exact .miss he
  all_goals first
    | cases h
      first
        | exact .mapOnMap
        | exact .distributeRight
        | exact .distributeLeft
        | exact .filledLeft
        | exact .nothingLeft
    | cases h

theorem fire_sound {inFunction : Bool} {left right result : Raw}
    (h : Raw.fire inFunction left right = some result) : Red (.meet left right) result := by
  unfold Raw.fire at h
  split at h
  · split at h
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [hc.1]
        exact .inMeetLeft .fill
      · exact apply_sound h
    · split at h
      · cases h
      · exact apply_sound h
    · exact apply_sound h
  · cases h

theorem stepIn_sound (inFunction : Bool) (t : Raw) :
    ∀ t', t.stepIn inFunction = some t' → Red t t' := by
  fun_induction Raw.stepIn inFunction t <;> intro t' h
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  case case1 => rename_i hf; subst h; exact fire_sound hf
  case case2 => rename_i hs ih; subst h; exact .inMeetRight (ih _ hs)
  case case3 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inMeetLeft (ih _ hy)
  case case4 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inOpened (ih _ hy)
  case case5 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inFilled (ih _ hy)
  case case6 => subst h; exact .unitRight
  case case7 => subst h; exact .unitLeft
  case case8 => rename_i hs ih; subst h; exact .inMergeLeft (ih _ hs)
  case case9 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inMergeRight (ih _ hy)
  case case10 => cases h

theorem step_sound (t : Raw) : ∀ t', t.step = some t' → Red t t' := stepIn_sound false t

inductive Reds : Raw → Raw → Prop where
  | refl (t : Raw) : Reds t t
  | step {t u w : Raw} : Red t u → Reds u w → Reds t w

theorem Reds.trans {a b c : Raw} (h1 : Reds a b) (h2 : Reds b c) : Reds a c := by
  induction h1 with
  | refl => exact h2
  | step r _ ih => exact .step r (ih h2)

theorem Reds.single {a b : Raw} (h : Red a b) : Reds a b :=
  .step h (.refl _)

theorem Reds.map (C : Raw → Raw) (hC : ∀ {a b}, Red a b → Red (C a) (C b)) {a b : Raw}
    (h : Reds a b) : Reds (C a) (C b) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (hC r) ih

end Core
