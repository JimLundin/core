import Reference.Reduce
import Reference.Subst

namespace Core

theorem step_app_fn (b v : Raw) (hv : v.isValue = true) :
    (Raw.app (.fn b) v).step = some (b.subst 0 v) := by
  simp [Raw.step, Raw.stepIn, hv]

theorem step_found (label : String) (value rest : Raw) :
    (Raw.app (.entry label value rest) (.index label)).step = some value := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply]

theorem step_pass (label other : String) (value rest : Raw) (h : other ≠ label) :
    (Raw.app (.entry label value rest) (.index other)).step =
      some (.app rest (.index other)) := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, h]

theorem step_empty (v : Raw) (hv : v.isValue = true) :
    (Raw.app .empty v).step = some .empty := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hv]

theorem step_choose (label : String) (value rest tag held : Raw)
    (hk : tag.headIsIndex = true) (hv : (Raw.app tag held).isValue = true) :
    (Raw.app (.entry label value rest) (.app tag held)).step =
      some (.app (.app (.entry label value rest) tag) held) := by
  simp only [Raw.isValue, hk, Bool.true_and, Bool.and_eq_true] at hv
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hk, hv]

def Raw.lookup (label : String) : Raw → Option Raw
  | .empty => some .empty
  | .entry other value rest => if other = label then some value else rest.lookup label
  | _ => none

theorem lookup_reds (label : String) (map result : Raw) (h : map.lookup label = some result) :
    Reds (.app map (.index label)) result := by
  induction map with
  | empty =>
      simp only [Raw.lookup, Option.some.injEq] at h
      subst h
      exact .single .nothing
  | entry other value rest _ ihr =>
      simp only [Raw.lookup] at h
      split at h
      · rename_i he
        subst he
        cases h
        exact .single .found
      · rename_i he
        exact .step (.pass (by simp [Raw.misses, Ne.symm he])) (ihr h)
  | _ => simp [Raw.lookup] at h

def Raw.isChain : Raw → Bool
  | .empty => true
  | .entry _ _ rest => rest.isChain
  | _ => false

theorem chain_on_map (map argument : Raw) (hm : map.isChain = true)
    (ha : ∀ label, argument.misses label = true) : Reds (.app map argument) .empty := by
  induction map with
  | empty => exact .single .nothing
  | entry label value rest _ ihr =>
      simp only [Raw.isChain] at hm
      exact .step (.pass (ha label)) (ihr hm)
  | _ => simp [Raw.isChain] at hm

theorem choosing (label other : String) (value rest held result : Raw)
    (h : (Raw.entry label value rest).lookup other = some result) :
    Reds (.app (.entry label value rest) (.app (.index other) held)) (.app result held) :=
  .step (.choose rfl) (Reds.map (Raw.app · held) .inAppFn (lookup_reds other _ result h))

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

theorem stepIn_app_define_name {v : Raw} (w : Raw) (n : Nat) (h : v.mentions 0 = true) :
    (Raw.app (.define v w) (.name n)).stepIn true = none := by
  simp [Raw.stepIn, Raw.unfoldsOn, Raw.unfolds, Raw.choosesOn, Raw.headIsIndex, h]

theorem step_app_eta (f v : Raw) (hv : v.isValue = true) :
    (Raw.app (.fn (.app (f.lift 0) (.name 0))) v).step = some (.app f v) := by
  rw [step_app_fn _ _ hv]
  simp [Raw.subst, lift_subst_self]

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
