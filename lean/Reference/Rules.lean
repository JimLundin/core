import Reference.Interp
import Reference.Subst

namespace Core

theorem step_define (v b : Raw) (hv : v.isValue = true) :
    (Raw.define v b).step = some (b.subst 0 (.define v v)) := by
  simp [Raw.step, Raw.stepIn, Raw.unfolds, hv]

theorem knownAt_name (p : Place) (i : Nat) : (Raw.name i).knownAt p = false := by
  cases p <;> rfl

theorem knownAt_subst (u : Raw) : ∀ (p : Place) (j : Nat) (s : Raw), u.knownAt p = true →
    (u.subst j s).knownAt p = true := by
  induction u with
  | name i =>
      intro p j s h
      rw [knownAt_name] at h
      cases h
  | pair a b iha ihb =>
      intro p j s h
      cases p with
      | nil => rfl
      | cons side p =>
          cases side
          · exact iha p j s h
          · exact ihb p j s h
  | _ =>
      intro p j s _
      cases p with
      | nil => rfl
      | cons side p => cases side <;> rfl

theorem unfoldsOn_knownAt {inFunction : Bool} {v u : Raw} (h : v.unfoldsOn inFunction u = true)
    {p : Place} (hp : p ∈ v.descentPlaces) : u.knownAt p = true := by
  simp only [Raw.unfoldsOn, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2 p hp

theorem unfoldsOn_inFunction {v u : Raw} (h : v.unfoldsOn true u = true) :
    v.onSmallerParts = true := by
  simp only [Raw.unfoldsOn, Raw.unfolds, Bool.and_eq_true] at h
  simpa using h.2

theorem stepIn_app_define_unfolds {inFunction : Bool} {v u : Raw} (w : Raw)
    (h : v.unfoldsOn inFunction u = true) :
    (Raw.app (.define v w) u).stepIn inFunction = some (.app (w.subst 0 (.define v v)) u) := by
  have hu : u.isValue = true := by
    simp only [Raw.unfoldsOn, Bool.and_eq_true] at h
    exact h.1.1.2
  cases u <;> simp_all [Raw.stepIn, Raw.isValue]

theorem stepIn_app_define_holds {inFunction : Bool} {v u : Raw} (w : Raw)
    (h : v.unfoldsOn inFunction u = false) (hu : u ≠ .fail) :
    (Raw.app (.define v w) u).stepIn inFunction =
      (u.stepIn inFunction).map (.app (.define v w)) := by
  cases u <;> simp_all [Raw.stepIn]

theorem stepIn_app_define_unknown {inFunction : Bool} {v u : Raw} (w : Raw) {p : Place}
    (hp : p ∈ v.descentPlaces) (hk : u.knownAt p = false) (hu : u ≠ .fail) :
    (Raw.app (.define v w) u).stepIn inFunction =
      (u.stepIn inFunction).map (.app (.define v w)) := by
  apply stepIn_app_define_holds w _ hu
  cases h : v.unfoldsOn inFunction u with
  | false => rfl
  | true => rw [unfoldsOn_knownAt h hp] at hk; cases hk

theorem stepIn_app_define_name {inFunction : Bool} {v : Raw} (w : Raw) (i : Nat) {p : Place}
    (hp : p ∈ v.descentPlaces) : (Raw.app (.define v w) (.name i)).stepIn inFunction = none := by
  rw [stepIn_app_define_unknown w hp (knownAt_name p i) (by simp)]
  rfl

theorem stepIn_define_inFunction {v : Raw} (b : Raw) (hv : v.isValue = true)
    (h : v.onSmallerParts = false) : (Raw.define v b).stepIn true = none := by
  simp [Raw.stepIn, Raw.unfolds, hv, h]

theorem stepIn_fn (inFunction : Bool) (b : Raw) :
    (Raw.fn b).stepIn inFunction = (b.stepIn true).map .fn := by
  simp [Raw.stepIn]

theorem stepIn_fnPair (inFunction : Bool) (b : Raw) :
    (Raw.fnPair b).stepIn inFunction = (b.stepIn true).map .fnPair := by
  simp [Raw.stepIn]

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
