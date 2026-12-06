import Reference.Interp
import Reference.Subst

namespace Core

theorem step_define (v b : Raw) (hv : v.isValue = true) :
    (Raw.define v b).step = some (b.subst 0 (.define v v)) := by
  simp [Raw.step, Raw.stepIn, hv]

theorem step_app_fn (b v : Raw) (hv : v.isValue = true) :
    (Raw.app (.fn b) v).step = some (b.subst 0 v) := by
  cases v <;> simp_all [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply]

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
  simp [Raw.step, Raw.stepIn, Raw.isValue, Raw.apply, Raw.waits]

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
