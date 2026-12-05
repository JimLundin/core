import Reference.Interp

namespace Core

theorem D (v b : Raw) (hv : v.isValue = true) :
    (Raw.define v b).step = some (b.subst 0 (.define v v)) := by
  simp [Raw.step, hv]

theorem S (b v : Raw) (hv : v.isValue = true) :
    (Raw.app (.fn b) v).step = some (b.subst 0 v) := by
  cases v <;> simp_all [Raw.step, Raw.isValue, Raw.apply]

theorem S_pair (b u v : Raw) (hu : u.isValue = true) (hv : v.isValue = true) :
    (Raw.app (.fnPair b) (.pair u v)).step = some ((b.subst 0 (v.lift 0)).subst 0 u) := by
  simp [Raw.step, Raw.isValue, Raw.apply, hu, hv]

theorem B_first (f g u : Raw) (hu : u.isValue = true) :
    (Raw.app (.block f g) (.app .first u)).step = some (.app f u) := by
  simp [Raw.step, Raw.isValue, Raw.apply, hu]

theorem B_second (f g u : Raw) (hu : u.isValue = true) :
    (Raw.app (.block f g) (.app .second u)).step = some (.app g u) := by
  simp [Raw.step, Raw.isValue, Raw.apply, hu]

theorem F1_fail (b : Raw) : (Raw.orElse .fail b).step = some b := rfl

theorem F1_value (a b : Raw) (ha : a.isValue = true) : (Raw.orElse a b).step = some a := by
  cases a <;> simp_all [Raw.step, Raw.isValue]

theorem check_int (n : Int) : (Raw.app .int (.lit n)).step = some (.lit n) := rfl

theorem check_int_fails : (Raw.app .int .unit).step = some .fail := rfl

theorem check_text (s : String) : (Raw.app .text (.str s)).step = some (.str s) := rfl

theorem prelude_ints (o : Op) (a b : Int) :
    (Raw.app (.op o) (.pair (.lit a) (.lit b))).step = some (o.ints a b) := by
  simp [Raw.step, Raw.isValue, Raw.apply, Raw.waits, Raw.view, Raw.val, Op.eval]

theorem prelude_texts (o : Op) (a b : String) :
    (Raw.app (.op o) (.pair (.str a) (.str b))).step = some (o.texts a b) := by
  simp [Raw.step, Raw.isValue, Raw.apply, Raw.waits, Raw.view, Raw.val, Op.eval]

theorem prelude_text (o : Op) (s : String) :
    (Raw.app (.op o) (.str s)).step = some (o.text s) := by
  simp [Raw.step, Raw.isValue, Raw.apply, Raw.waits, Raw.view, Raw.val, Op.eval]

theorem prelude_waits (o : Op) (h : o.onInts = true) (i : Nat) (n : Int) :
    (Raw.app (.op o) (.pair (.input .int i) (.lit n))).step = none := by
  simp [Raw.step, Raw.isValue, Raw.apply, Raw.waits, Raw.view, Raw.val, Op.eval, Val.intLike, h]

theorem lift_subst (t : Raw) : ∀ (c : Nat) (s : Raw), (t.lift c).subst c s = t := by
  induction t with
  | name n =>
      intro c s
      by_cases h : n < c
      · have h1 : ¬ n = c := by omega
        have h2 : ¬ n > c := by omega
        simp [Raw.lift, Raw.subst, h, h1, h2]
      · have h1 : ¬ n + 1 = c := by omega
        have h2 : n + 1 > c := by omega
        simp [Raw.lift, Raw.subst, h, h1, h2]
  | fn b ih => intro c s; simp [Raw.lift, Raw.subst, ih]
  | fnPair b ih => intro c s; simp [Raw.lift, Raw.subst, ih]
  | block f g ihf ihg => intro c s; simp [Raw.lift, Raw.subst, ihf, ihg]
  | app f v ihf ihv => intro c s; simp [Raw.lift, Raw.subst, ihf, ihv]
  | pair u v ihu ihv => intro c s; simp [Raw.lift, Raw.subst, ihu, ihv]
  | define v b ihv ihb => intro c s; simp [Raw.lift, Raw.subst, ihv, ihb]
  | orElse a b iha ihb => intro c s; simp [Raw.lift, Raw.subst, iha, ihb]
  | _ => intro c s; simp [Raw.lift, Raw.subst]

theorem E (f v : Raw) (hv : v.isValue = true) :
    (Raw.app (.fn (.app (f.lift 0) (.name 0))) v).step = some (.app f v) := by
  rw [S _ _ hv]
  simp [Raw.subst, lift_subst]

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
