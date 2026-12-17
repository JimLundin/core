import Reference.Interp

namespace Core

inductive Red : Raw → Raw → Prop where
  | close {label : String} {body content : Raw} :
      Red (.meet (.opened label body) (.closed label content))
        (body.subst 0 (Raw.held label content))
  | closeExchanged {label : String} {body content : Raw} :
      Red (.meet (.closed label content) (.opened label body))
        (body.subst 0 (Raw.held label content))
  | miss {label other : String} {body content : Raw} : other ≠ label →
      Red (.meet (.opened label body) (.closed other content)) .one
  | missExchanged {label other : String} {body content : Raw} : other ≠ label →
      Red (.meet (.closed other content) (.opened label body)) .one
  | openedOnOpened {label other : String} {body body' : Raw} :
      Red (.meet (.opened label body) (.opened other body')) .one
  | closedOnClosed {label other : String} {content content' : Raw} :
      Red (.meet (.closed label content) (.closed other content')) .one
  | meetZeroLeft {right : Raw} : Red (.meet .zero right) .zero
  | meetZeroRight {left : Raw} : Red (.meet left .zero) .zero
  | meetSumLeft {first second right : Raw} :
      Red (.meet (.sum first second) right) (.sum (.meet first right) (.meet second right))
  | meetSumRight {left first second : Raw} :
      Red (.meet left (.sum first second)) (.sum (.meet left first) (.meet left second))
  | meetOneLeft {right : Raw} : right.isNames = true → Red (.meet .one right) .one
  | meetOneRight {left : Raw} : left.isNames = true → Red (.meet left .one) .one
  | meetProductLeft {first second right : Raw} : right.isNames = true →
      Red (.meet (.product first second) right)
        (.product (.meet first right) (.meet second right))
  | meetProductRight {left first second : Raw} : left.isNames = true →
      Red (.meet left (.product first second))
        (.product (.meet left first) (.meet left second))
  | sumZeroLeft {right : Raw} : Red (.sum .zero right) right
  | sumZeroRight {left : Raw} : Red (.sum left .zero) left
  | productZeroLeft {right : Raw} : Red (.product .zero right) .zero
  | productZeroRight {left : Raw} : Red (.product left .zero) .zero
  | productOneLeft {right : Raw} : Red (.product .one right) right
  | productOneRight {left : Raw} : Red (.product left .one) left
  | productSumLeft {first second right : Raw} :
      Red (.product (.sum first second) right)
        (.sum (.product first right) (.product second right))
  | productSumRight {left first second : Raw} :
      Red (.product left (.sum first second))
        (.sum (.product left first) (.product left second))
  | inClosed {label : String} {content content' : Raw} : Red content content' →
      Red (.closed label content) (.closed label content')
  | inOpened {label : String} {body body' : Raw} : Red body body' →
      Red (.opened label body) (.opened label body')
  | inSumLeft {left left' right : Raw} : Red left left' →
      Red (.sum left right) (.sum left' right)
  | inSumRight {left right right' : Raw} : Red right right' →
      Red (.sum left right) (.sum left right')
  | inProductLeft {left left' right : Raw} : Red left left' →
      Red (.product left right) (.product left' right)
  | inProductRight {left right right' : Raw} : Red right right' →
      Red (.product left right) (.product left right')
  | inMeetLeft {left left' right : Raw} : Red left left' →
      Red (.meet left right) (.meet left' right)
  | inMeetRight {left right right' : Raw} : Red right right' →
      Red (.meet left right) (.meet left right')

theorem contracted_sound {inOpened : Bool} {left right result : Raw}
    (h : Raw.contracted inOpened left right = some result) : Red (.meet left right) result := by
  unfold Raw.contracted at h
  split at h
  · split at h
    · rename_i he
      subst he
      split at h
      · cases h
      · cases h
        exact .close
    · rename_i he
      cases h
      exact .miss he
  · split at h
    · rename_i he
      subst he
      split at h
      · cases h
      · cases h
        exact .closeExchanged
    · rename_i he
      cases h
      exact .missExchanged he
  · cases h
    exact .openedOnOpened
  · cases h
    exact .closedOnClosed
  · cases h

theorem spreadOver_sound {inOpened : Bool} {left right result : Raw}
    (h : Raw.spreadOver inOpened left right = some result) : Red (.meet left right) result := by
  unfold Raw.spreadOver at h
  split at h
  · rename_i hn
    split at h
    · cases h
      exact .meetOneRight hn
    · cases h
      exact .meetProductRight hn
    · exact contracted_sound h
  · cases h

theorem fire_sound {inOpened : Bool} {left right result : Raw}
    (h : Raw.fire inOpened left right = some result) : Red (.meet left right) result := by
  unfold Raw.fire at h
  split at h
  · cases h
    exact .meetZeroLeft
  · cases h
    exact .meetZeroRight
  · cases h
    exact .meetSumLeft
  · cases h
    exact .meetSumRight
  · split at h
    · rename_i hn
      split at h
      · cases h
        exact .meetOneLeft hn
      · cases h
        exact .meetProductLeft hn
      · exact spreadOver_sound h
    · exact spreadOver_sound h

theorem gathered_sound {left right result : Raw}
    (h : Raw.gathered left right = some result) : Red (.product left right) result := by
  unfold Raw.gathered at h
  split at h
  all_goals first
    | cases h
      first
        | exact .productZeroLeft
        | exact .productZeroRight
        | exact .productOneLeft
        | exact .productOneRight
        | exact .productSumLeft
        | exact .productSumRight
    | cases h

theorem stepIn_sound (inOpened : Bool) (t : Raw) :
    ∀ t', t.stepIn inOpened = some t' → Red t t' := by
  fun_induction Raw.stepIn inOpened t <;> intro t' h
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  case case1 => rename_i hs ih; subst h; exact .inMeetRight (ih _ hs)
  case case2 => rename_i hs _ ih; subst h; exact .inMeetLeft (ih _ hs)
  case case3 => exact fire_sound h
  case case4 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inOpened (ih _ hy)
  case case5 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inClosed (ih _ hy)
  case case6 => rename_i hs ih; subst h; exact .inSumLeft (ih _ hs)
  case case7 => rename_i hs _ ih; subst h; exact .inSumRight (ih _ hs)
  case case8 => subst h; exact .sumZeroLeft
  case case9 => subst h; exact .sumZeroRight
  case case10 => cases h
  case case11 => rename_i hs ih; subst h; exact .inProductLeft (ih _ hs)
  case case12 => rename_i hs _ ih; subst h; exact .inProductRight (ih _ hs)
  case case13 => exact gathered_sound h
  case case14 => cases h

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
