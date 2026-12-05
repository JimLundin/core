import Reference.Interp

namespace Core

inductive Red : Raw → Raw → Prop where
  | apply {f v r : Raw} : f.isValue = true → v.isValue = true → Raw.apply f v = some r →
      Red (.app f v) r
  | failFn {v : Raw} : Red (.app .fail v) .fail
  | failArg {f : Raw} : Red (.app f .fail) .fail
  | failLeft {v : Raw} : Red (.pair .fail v) .fail
  | failRight {u : Raw} : Red (.pair u .fail) .fail
  | wrap {u v p : Raw} : Raw.wrapped u v = some p → Red (.pair u v) p
  | unfold {v b : Raw} : v.isValue = true → Red (.define v b) (b.subst 0 (.define v v))
  | inFn {b b' : Raw} : Red b b' → Red (.fn b) (.fn b')
  | inFnPair {b b' : Raw} : Red b b' → Red (.fnPair b) (.fnPair b')
  | inFnOf {a : Atom} {b b' : Raw} : Red b b' → Red (.fnOf a b) (.fnOf a b')
  | inBlockLeft {f f' g : Raw} : Red f f' → Red (.block f g) (.block f' g)
  | inBlockRight {f g g' : Raw} : Red g g' → Red (.block f g) (.block f g')
  | inPairLeft {u u' v : Raw} : Red u u' → Red (.pair u v) (.pair u' v)
  | inPairRight {u v v' : Raw} : Red v v' → Red (.pair u v) (.pair u v')
  | inAppFn {f f' v : Raw} : Red f f' → Red (.app f v) (.app f' v)
  | inAppArg {f v v' : Raw} : Red v v' → Red (.app f v) (.app f v')
  | inDefineValue {v v' b : Raw} : Red v v' → Red (.define v b) (.define v' b)
  | inDefineBody {v b b' : Raw} : Red b b' → Red (.define v b) (.define v b')

theorem stepIn_sound (asked : Bool) (t : Raw) : ∀ t', t.stepIn asked = some t' → Red t t' := by
  fun_induction Raw.stepIn asked t <;> intro t' h
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  case case5 => rename_i hv; subst h; exact Red.unfold hv
  case case6 => rename_i hs ih; subst h; exact Red.inDefineValue (ih _ hs)
  case case7 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inDefineBody (ih _ hy)
  case case8 =>
    rename_i hv; subst h; simp only [Bool.and_eq_true] at hv
    exact Red.inAppFn (Red.unfold hv.1.1.1)
  case case9 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inAppArg (ih _ hy)
  case case11 | case15 | case18 =>
    rename_i hs ih; subst h; exact Red.inAppArg (Red.inPairLeft (ih _ hs))
  case case12 p hw _ => subst h; exact Red.inAppArg (Red.wrap hw)
  case case13 =>
    rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inAppArg (Red.inPairRight (Red.inFn (ih _ hy)))
  case case16 =>
    rename_i ih; obtain ⟨y, hy, rfl⟩ := h
    exact Red.inAppArg (Red.inPairRight (Red.inFnOf (ih _ hy)))
  case case19 =>
    rename_i ih; obtain ⟨y, hy, rfl⟩ := h
    exact Red.inAppArg (Red.inPairRight (Red.inFnPair (ih _ hy)))
  case case20 =>
    rename_i f v _ _ _ _ _ _ r hr
    subst h
    by_cases hfv : (f.isValue && v.isValue) = true
    · simp only [hfv, ite_true] at hr
      simp only [Bool.and_eq_true] at hfv
      exact Red.apply hfv.1 hfv.2 hr
    · simp [hfv] at hr
  case case21 => rename_i hs ih; subst h; exact Red.inAppFn (ih _ hs)
  case case22 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inAppArg (ih _ hy)
  case case23 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inFn (ih _ hy)
  case case24 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inFnPair (ih _ hy)
  case case25 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inFnOf (ih _ hy)
  case case26 => rename_i hs ih; subst h; exact Red.inBlockLeft (ih _ hs)
  case case27 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inBlockRight (ih _ hy)
  case case28 => rename_i hw; subst h; exact Red.wrap hw
  case case29 => rename_i hs ih; subst h; exact Red.inPairLeft (ih _ hs)
  case case30 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inPairRight (ih _ hy)
  case case31 => cases h
  case case10 | case14 | case17 => subst h; exact Red.inAppArg Red.failLeft
  all_goals
    subst h
    first
      | exact Red.failFn | exact Red.failArg | exact Red.failLeft | exact Red.failRight

theorem step_sound (t : Raw) : ∀ t', t.step = some t' → Red t t' := stepIn_sound false t

end Core
