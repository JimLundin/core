import Reference.Interp

namespace Core

def Raw.hasFailingPart : Raw → Bool
  | .app .fail _ => true
  | .app _ .fail => true
  | .pair .fail _ => true
  | .pair _ .fail => true
  | _ => false

theorem hasFailingPart_app_fail (f : Raw) : (Raw.app f .fail).hasFailingPart = true := by
  cases f <;> rfl

theorem hasFailingPart_pair_fail (u : Raw) : (Raw.pair u .fail).hasFailingPart = true := by
  cases u <;> rfl

theorem hasFailingPart_app {f v : Raw} (h : (Raw.app f v).hasFailingPart = true) :
    f = .fail ∨ v = .fail := by
  unfold Raw.hasFailingPart at h
  split at h <;> simp_all

theorem hasFailingPart_pair {u v : Raw} (h : (Raw.pair u v).hasFailingPart = true) :
    u = .fail ∨ v = .fail := by
  unfold Raw.hasFailingPart at h
  split at h <;> simp_all

inductive Red : Context → Raw → Raw → Prop where
  | apply {context : Context} {f v r : Raw} : f.isValue = true → v.isValue = true →
      Raw.apply f v = some r → Red context (.app f v) r
  | fail {context : Context} {t : Raw} : t.hasFailingPart = true → Red context t .fail
  | unfold {context : Context} {v b : Raw} : v.isValue = true →
      Red context (.define v b) (b.subst 0 (.define v v))
  | known {context : Context} {check v : Raw} : v.hasPassed context check = true →
      Red context (.app check v) v
  | inFn {context : Context} {b b' : Raw} : Red ([] :: context) b b' →
      Red context (.fn b) (.fn b')
  | inFnPair {context : Context} {b b' : Raw} : Red ([] :: [] :: context) b b' →
      Red context (.fnPair b) (.fnPair b')
  | inBlockLeft {context : Context} {f f' g : Raw} : Red context f f' →
      Red context (.block f g) (.block f' g)
  | inBlockRight {context : Context} {f g g' : Raw} : Red context g g' →
      Red context (.block f g) (.block f g')
  | inPairLeft {context : Context} {u u' v : Raw} : Red context u u' →
      Red context (.pair u v) (.pair u' v)
  | inPairRight {context : Context} {u v v' : Raw} : Red context v v' →
      Red context (.pair u v) (.pair u v')
  | inAppFn {context : Context} {f f' v : Raw} : Red context f f' →
      Red context (.app f v) (.app f' v)
  | inAppArg {context : Context} {f v v' : Raw} : Red context v v' →
      Red context (.app f v) (.app f v')
  | inApplied {context : Context} {known : List Raw} {b b' v : Raw} :
      (∀ check ∈ known, v.passes context check = true) → Red (known :: context) b b' →
      Red context (.app (.fn b) v) (.app (.fn b') v)
  | inDefineValue {context : Context} {v v' b : Raw} : Red ([] :: context) v v' →
      Red context (.define v b) (.define v' b)
  | inDefineBody {context : Context} {v b b' : Raw} : Red ([] :: context) b b' →
      Red context (.define v b) (.define v b')

theorem passes_of_mem_checksPassed {context : Context} {argument check : Raw}
    (h : check ∈ argument.checksPassed context) : argument.passes context check = true :=
  (List.mem_filter.mp h).2

theorem stepIn_sound (context : Context) (inFunction : Bool) (t : Raw) :
    ∀ t', t.stepIn context inFunction = some t' → Red context t t' := by
  fun_induction Raw.stepIn context inFunction t <;> intro t' h
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  case case5 => rename_i hv _; subst h; exact Red.unfold hv
  case case6 => cases h
  case case7 => rename_i hs ih; subst h; exact Red.inDefineValue (ih _ hs)
  case case8 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inDefineBody (ih _ hy)
  case case9 =>
    rename_i hv; subst h; simp only [Raw.unfoldsOn, Bool.and_eq_true] at hv
    exact Red.inAppFn (Red.unfold hv.1.1.1)
  case case10 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inAppArg (ih _ hy)
  case case11 => rename_i hv; subst h; exact Red.apply rfl hv rfl
  case case12 => rename_i hs ih; subst h; exact Red.inAppArg (ih _ hs)
  case case13 =>
    rename_i ih
    obtain ⟨y, hy, rfl⟩ := h
    exact Red.inApplied (fun _ ↦ passes_of_mem_checksPassed) (ih _ hy)
  case case14 =>
    rename_i f v _ _ _ _ r hr
    subst h
    by_cases hfv : (f.isValue && v.isValue) = true
    · simp only [hfv, ite_true] at hr
      simp only [Bool.and_eq_true] at hfv
      exact Red.apply hfv.1 hfv.2 hr
    · simp [hfv] at hr
  case case15 => rename_i hp; subst h; exact Red.known hp
  case case16 => rename_i hs ih; subst h; exact Red.inAppArg (ih _ hs)
  case case17 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inAppFn (ih _ hy)
  case case18 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inFn (ih _ hy)
  case case19 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inFnPair (ih _ hy)
  case case20 => rename_i hs ih; subst h; exact Red.inBlockLeft (ih _ hs)
  case case21 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inBlockRight (ih _ hy)
  case case22 => rename_i hs ih; subst h; exact Red.inPairLeft (ih _ hs)
  case case23 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact Red.inPairRight (ih _ hy)
  case case24 => cases h
  all_goals
    subst h
    first
      | exact Red.fail rfl
      | exact Red.fail (hasFailingPart_app_fail _)
      | exact Red.fail (hasFailingPart_pair_fail _)

theorem step_sound (t : Raw) : ∀ t', t.step = some t' → Red [] t t' := stepIn_sound [] false t

end Core
