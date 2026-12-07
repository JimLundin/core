import Reference.Interp
import Reference.Subst

namespace Core

theorem step_define (v b : Raw) (hv : v.isValue = true) :
    (Raw.define v b).step = some (b.subst 0 (.define v v)) := by
  simp [Raw.step, Raw.stepIn, Raw.unfolds, hv]

theorem step_app_define (v w u : Raw) (hv : v.isValue = true) (hu : u.isValue = true) :
    (Raw.app (.define v w) u).step = some (.app (w.subst 0 (.define v v)) u) := by
  cases u <;> simp_all [Raw.step, Raw.stepIn, Raw.unfoldsOn, Raw.unfolds, Raw.isValue]

theorem stepIn_app_define_inFunction {v : Raw} (context : Context) (w u : Raw)
    (h : v.mentions 0 = true) (hc : v.choosesOn u = false) (hu : u ≠ .fail) :
    (Raw.app (.define v w) u).stepIn context true =
      (u.stepIn context true).map (.app (.define v w)) := by
  cases u <;> simp_all [Raw.stepIn, Raw.unfoldsOn, Raw.unfolds]

theorem step_app_fn (b v : Raw) (hv : v.isValue = true) :
    (Raw.app (.fn b) v).step = some (b.subst 0 v) := by
  cases v <;> simp_all [Raw.step, Raw.stepIn, Raw.isValue]

theorem step_app_fnPair (b u v : Raw) (hu : u.isValue = true) (hv : v.isValue = true) :
    (Raw.app (.fnPair b) (.pair u v)).step = some ((b.subst 0 (v.lift 0)).subst 0 u) := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hu, hv]

theorem step_app_block_first (f g u : Raw) (hu : u.isValue = true) :
    (Raw.app (.block f g) (.app .first u)).step = some (.app f u) := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hu]

theorem step_app_block_second (f g u : Raw) (hu : u.isValue = true) :
    (Raw.app (.block f g) (.app .second u)).step = some (.app g u) := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, hu]

theorem check_int (n : Int) : (Raw.app .int (.lit n)).step = some (.lit n) := rfl

theorem check_int_fails : (Raw.app .int .unit).step = some .fail := rfl

theorem prelude_ints (o : Op) (a b : Int) :
    (Raw.app (.op o) (.pair (.lit a) (.lit b))).step = some (o.ints a b) := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, Raw.waits, Raw.num, Op.eval]

theorem prelude_waits (o : Op) (i : Nat) (n : Int) :
    (Raw.app (.op o) (.pair (.name i) (.lit n))).step = none := by
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, Raw.waits, Raw.hasPassed]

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
