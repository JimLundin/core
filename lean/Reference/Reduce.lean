import Reference.Interp

namespace Core

def Raw.isDefine : Raw → Bool
  | .define _ _ => true
  | _ => false

inductive Red : Raw → Raw → Prop where
  | apply {f v r : Raw} : f.isValue = true → v.isValue = true → Raw.apply f v = some r →
      Red (.app f v) r
  | failFn {v : Raw} : Red (.app .fail v) .fail
  | failArg {f : Raw} : Red (.app f .fail) .fail
  | failLeft {v : Raw} : Red (.pair .fail v) .fail
  | failRight {u : Raw} : Red (.pair u .fail) .fail
  | otherwise {b : Raw} : Red (.orElse .fail b) b
  | settled {a b : Raw} : a.isValue = true → Red (.orElse a b) a
  | unfold {v b : Raw} : Red (.define v b) (b.subst 0 (.define v v))
  | unfoldApp {v w u : Raw} : u.isValue = true → u.shapeKnown = true →
      Red (.app (.define v w) u) (.app (w.subst 0 (.define v v)) u)
  | inFn {b b' : Raw} : Red b b' → Red (.fn b) (.fn b')
  | inFnPair {b b' : Raw} : Red b b' → Red (.fnPair b) (.fnPair b')
  | inBlockLeft {f f' g : Raw} : Red f f' → Red (.block f g) (.block f' g)
  | inBlockRight {f g g' : Raw} : Red g g' → Red (.block f g) (.block f g')
  | inPairLeft {u u' v : Raw} : Red u u' → Red (.pair u v) (.pair u' v)
  | inPairRight {u v v' : Raw} : Red v v' → Red (.pair u v) (.pair u v')
  | inOrElse {a a' b : Raw} : Red a a' → Red (.orElse a b) (.orElse a' b)
  | inAppFn {f f' v : Raw} : f.isDefine = false → Red f f' → Red (.app f v) (.app f' v)
  | inAppArg {f v v' : Raw} : Red v v' → Red (.app f v) (.app f v')

theorem step_sound (t : Raw) : ∀ t', t.step = some t' → Red t t' := by
  fun_induction Raw.step t <;> intro t' h
  all_goals (try simp only [Option.some.injEq] at h)
  case case6 => rename_i a b _ hv; subst h; exact Red.settled hv
  case case7 =>
    rename_i a b _ _ ih
    cases hs : a.step with
    | none => simp [hs] at h
    | some y => simp [hs] at h; subst h; exact Red.inOrElse (ih _ hs)
  case case9 => rename_i v w u _ hr; subst h; simp at hr; exact Red.unfoldApp hr.1 hr.2
  case case10 =>
    rename_i v w u _ _ ih
    cases hs : u.step with
    | none => simp [hs] at h
    | some y => simp [hs] at h; subst h; exact Red.inAppArg (ih _ hs)
  case case11 =>
    rename_i f v _ _ _ r hr
    subst h
    by_cases hfv : (f.isValue && v.isValue) = true
    · simp only [hfv, ite_true] at hr
      simp only [Bool.and_eq_true] at hfv
      exact Red.apply hfv.1 hfv.2 hr
    · simp [hfv] at hr
  case case12 =>
    rename_i f v _ _ hd _ f' hs ih
    subst h
    exact Red.inAppFn (by cases f <;> simp_all [Raw.isDefine]) (ih _ hs)
  case case13 =>
    rename_i f v _ _ _ _ _ _ ih
    cases hs : v.step with
    | none => simp [hs] at h
    | some y => simp [hs] at h; subst h; exact Red.inAppArg (ih _ hs)
  case case14 =>
    rename_i b ih
    cases hs : b.step with
    | none => simp [hs] at h
    | some y => simp [hs] at h; subst h; exact Red.inFn (ih _ hs)
  case case15 =>
    rename_i b ih
    cases hs : b.step with
    | none => simp [hs] at h
    | some y => simp [hs] at h; subst h; exact Red.inFnPair (ih _ hs)
  case case16 => rename_i f g f' hs ih; subst h; exact Red.inBlockLeft (ih _ hs)
  case case17 =>
    rename_i f g _ _ ih
    cases hs : g.step with
    | none => simp [hs] at h
    | some y => simp [hs] at h; subst h; exact Red.inBlockRight (ih _ hs)
  case case18 => rename_i u v _ _ f' hs ih; subst h; exact Red.inPairLeft (ih _ hs)
  case case19 =>
    rename_i u v _ _ _ _ ih
    cases hs : v.step with
    | none => simp [hs] at h
    | some y => simp [hs] at h; subst h; exact Red.inPairRight (ih _ hs)
  case case20 => cases h
  all_goals
    subst h
    first
      | exact Red.failFn | exact Red.failArg | exact Red.failLeft | exact Red.failRight
      | exact Red.otherwise | exact Red.unfold

end Core
