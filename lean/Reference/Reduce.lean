import Reference.Interp

namespace Core

inductive Red : Raw → Raw → Prop where
  | substitute {body argument : Raw} : Red (.app (.fn body) argument) (body.subst 0 argument)
  | found {label : String} {value rest : Raw} :
      Red (.app (.entry label value rest) (.index label)) value
  | pass {label : String} {value rest argument : Raw} : argument.misses label = true →
      Red (.app (.entry label value rest) argument) (.app rest argument)
  | nothing {argument : Raw} : Red (.app .empty argument) .empty
  | choose {label : String} {value rest tag held : Raw} : tag.headIsIndex = true →
      Red (.app (.entry label value rest) (.app tag held))
        (.app (.app (.entry label value rest) tag) held)
  | unfold {value body : Raw} : Red (.define value body) (body.subst 0 (.define value value))
  | inFn {b b' : Raw} : Red b b' → Red (.fn b) (.fn b')
  | inEntryValue {label : String} {value value' rest : Raw} : Red value value' →
      Red (.entry label value rest) (.entry label value' rest)
  | inEntryRest {label : String} {value rest rest' : Raw} : Red rest rest' →
      Red (.entry label value rest) (.entry label value rest')
  | inAppFn {f f' v : Raw} : Red f f' → Red (.app f v) (.app f' v)
  | inAppArg {f v v' : Raw} : Red v v' → Red (.app f v) (.app f v')
  | inDefineValue {v v' b : Raw} : Red v v' → Red (.define v b) (.define v' b)
  | inDefineBody {v b b' : Raw} : Red b b' → Red (.define v b) (.define v b')

theorem apply_sound {f v r : Raw} (h : Raw.apply f v = some r) : Red (.app f v) r := by
  unfold Raw.apply at h
  split at h
  · cases h
    exact .substitute
  · cases h
    exact .nothing
  · rename_i label value rest other
    split at h
    · rename_i he
      cases h
      subst he
      exact .found
    · rename_i he
      cases h
      exact .pass (by simp [Raw.misses, he])
  · split at h
    · cases h
      exact .choose (by assumption)
    · cases h
  · split at h
    · cases h
      exact .pass (by assumption)
    · cases h
  · cases h

theorem stepIn_sound (inFunction : Bool) (t : Raw) :
    ∀ t', t.stepIn inFunction = some t' → Red t t' := by
  fun_induction Raw.stepIn inFunction t <;> intro t' h
  all_goals (try simp only [Option.some.injEq] at h)
  all_goals (try simp only [Option.map_eq_some_iff] at h)
  case case1 => subst h; exact .unfold
  case case2 => cases h
  case case3 => rename_i hs ih; subst h; exact .inDefineValue (ih _ hs)
  case case4 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inDefineBody (ih _ hy)
  case case5 => subst h; exact .inAppFn .unfold
  case case6 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inAppArg (ih _ hy)
  case case7 => subst h; exact .substitute
  case case8 => rename_i hs ih; subst h; exact .inAppArg (ih _ hs)
  case case9 =>
    rename_i ih
    obtain ⟨y, hy, rfl⟩ := h
    exact .inAppFn (.inFn (ih _ hy))
  case case10 =>
    rename_i hr
    subst h
    split at hr
    · exact apply_sound hr
    · cases hr
  case case11 => rename_i hs ih; subst h; exact .inAppArg (ih _ hs)
  case case12 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inAppFn (ih _ hy)
  case case13 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inFn (ih _ hy)
  case case14 => rename_i hs ih; subst h; exact .inEntryValue (ih _ hs)
  case case15 => rename_i ih; obtain ⟨y, hy, rfl⟩ := h; exact .inEntryRest (ih _ hy)
  case case16 => cases h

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
