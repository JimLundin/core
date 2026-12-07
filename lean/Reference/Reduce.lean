import Reference.Interp

namespace Core

inductive Red : Raw → Raw → Prop where
  | meet {label : String} {body content : Raw} :
      Red (.app (.opened label body) (.filled label content)) (body.subst 0 content)
  | miss {label other : String} {body content : Raw} : other ≠ label →
      Red (.app (.opened label body) (.filled other content)) .empty
  | mapOnMap {label other : String} {body body' : Raw} :
      Red (.app (.opened label body) (.opened other body')) .empty
  | distributeLeft {first second argument : Raw} :
      Red (.app (.merge first second) argument)
        (.merge (.app first argument) (.app second argument))
  | distributeRight {label : String} {body first second : Raw} :
      Red (.app (.opened label body) (.merge first second))
        (.merge (.app (.opened label body) first) (.app (.opened label body) second))
  | nothingLeft {argument : Raw} : Red (.app .empty argument) .empty
  | nothingRight {label : String} {body : Raw} : Red (.app (.opened label body) .empty) .empty
  | unitLeft {right : Raw} : Red (.merge .empty right) right
  | unitRight {left : Raw} : Red (.merge left .empty) left
  | unfold {value body : Raw} : Red (.define value body) (body.subst 0 (.define value value))
  | inFilled {label : String} {content content' : Raw} : Red content content' →
      Red (.filled label content) (.filled label content')
  | inOpened {label : String} {body body' : Raw} : Red body body' →
      Red (.opened label body) (.opened label body')
  | inMergeLeft {left left' right : Raw} : Red left left' →
      Red (.merge left right) (.merge left' right)
  | inMergeRight {left right right' : Raw} : Red right right' →
      Red (.merge left right) (.merge left right')
  | inAppFunction {f f' v : Raw} : Red f f' → Red (.app f v) (.app f' v)
  | inAppArgument {f v v' : Raw} : Red v v' → Red (.app f v) (.app f v')
  | inDefineValue {v v' b : Raw} : Red v v' → Red (.define v b) (.define v' b)
  | inDefineBody {v b b' : Raw} : Red b b' → Red (.define v b) (.define v b')

theorem apply_sound {f v r : Raw} (h : Raw.apply f v = some r) : Red (.app f v) r := by
  unfold Raw.apply at h
  split at h
  · split at h
    · rename_i he
      cases h
      subst he
      exact .meet
    · rename_i he
      cases h
      exact .miss he
  all_goals first
    | cases h
      first
        | exact .mapOnMap
        | exact .distributeRight
        | exact .nothingRight
        | exact .distributeLeft
        | exact .nothingLeft
    | cases h

theorem stepIn_sound (inFunction : Bool) (t : Raw) :
    ∀ t', t.stepIn inFunction = some t' → Red t t' := by
  fun_induction Raw.stepIn inFunction t <;> intro t' h
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  case case1 => subst h; exact .unfold
  case case2 => cases h
  case case3 => rename_i hs ih; subst h; exact .inDefineValue (ih _ hs)
  case case4 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inDefineBody (ih _ hy)
  case case5 => subst h; exact .inAppFunction .unfold
  case case6 => rename_i hs ih; subst h; exact .inAppArgument (ih _ hs)
  case case7 => cases h
  case case8 =>
    rename_i ih
    obtain ⟨y, hy, rfl⟩ := h
    exact .inAppFunction (.inDefineValue (ih _ hy))
  case case9 =>
    rename_i hr
    subst h
    split at hr
    · exact apply_sound hr
    · cases hr
  case case10 => rename_i hs ih; subst h; exact .inAppArgument (ih _ hs)
  case case11 =>
    rename_i ih
    obtain ⟨y, hy, rfl⟩ := h
    exact .inAppFunction (.inOpened (ih _ hy))
  case case12 =>
    rename_i hr
    subst h
    split at hr
    · exact apply_sound hr
    · cases hr
  case case13 => rename_i hs ih; subst h; exact .inAppArgument (ih _ hs)
  case case14 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inAppFunction (ih _ hy)
  case case15 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inOpened (ih _ hy)
  case case16 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inFilled (ih _ hy)
  case case17 => subst h; exact .unitRight
  case case18 => subst h; exact .unitLeft
  case case19 => rename_i hs ih; subst h; exact .inMergeLeft (ih _ hs)
  case case20 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inMergeRight (ih _ hy)
  case case21 => cases h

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
