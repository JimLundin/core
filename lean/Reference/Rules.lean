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

theorem knownAt_of_closed (u : Raw) (h : ∀ c, u.mentions c = false) :
    ∀ p : Place, u.knownAt p = true := by
  induction u with
  | name i => simpa [Raw.mentions] using h i
  | pair a b iha ihb =>
      intro p
      have ha : ∀ c, a.mentions c = false := fun c ↦ by
        have := h c
        simp only [Raw.mentions, Bool.or_eq_false_iff] at this
        exact this.1
      have hb : ∀ c, b.mentions c = false := fun c ↦ by
        have := h c
        simp only [Raw.mentions, Bool.or_eq_false_iff] at this
        exact this.2
      cases p with
      | nil => rfl
      | cons side p =>
          cases side
          · exact iha ha p
          · exact ihb hb p
  | _ =>
      intro p
      cases p with
      | nil => rfl
      | cons side p => cases side <;> rfl

theorem step_app_define (v w u : Raw) (hv : v.isValue = true) (hu : u.isValue = true)
    (h : ∀ c, u.mentions c = false) :
    (Raw.app (.define v w) u).step = some (.app (w.subst 0 (.define v v)) u) := by
  have hk : (v.descentPlaces.all fun p ↦ u.knownAt p) = true :=
    List.all_eq_true.mpr fun p _ ↦ knownAt_of_closed u h p
  cases u <;> simp_all [Raw.step, Raw.stepIn, Raw.unfoldsOn, Raw.unfolds, Raw.isValue]

theorem selfCalls_ne_nil (self : Nat) (env : List Info) (bind : Info) (t : Raw) :
    t.mentions self = true → t.selfCalls self env bind ≠ [] := by
  fun_induction Raw.selfCalls self env bind t <;> intro h
  all_goals simp_all [Raw.mentions]
  all_goals grind

theorem recursion_ne_nil {v : Raw} (h : v.mentions 0 = true) : v.recursion ≠ [] := by
  unfold Raw.recursion
  split
  · exact selfCalls_ne_nil _ _ _ _ (by simpa [Raw.mentions] using h)
  · exact selfCalls_ne_nil _ _ _ _ (by simpa [Raw.mentions] using h)
  · exact selfCalls_ne_nil _ _ _ _ h

theorem Measure.places_ne_nil (m : Measure) : m.places ≠ [] := by
  cases m <;> simp [Measure.places]

theorem descentPlaces_ne_nil {v : Raw} (hr : v.recursion ≠ []) (hs : v.onSmallerParts = true) :
    v.descentPlaces ≠ [] := by
  unfold Raw.onSmallerParts orderedCalls at hs
  unfold Raw.descentPlaces
  cases hc : v.recursion with
  | nil => exact absurd hc hr
  | cons c cs =>
      rw [hc] at hs
      simp only [List.length_cons, ordered, List.any_eq_true, Bool.and_eq_true] at hs
      obtain ⟨m, _, ⟨_, d, hd, hdm⟩, _⟩ := hs
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ m.places_ne_nil
      exact List.ne_nil_of_mem
        (List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr ⟨m, List.contains_iff_mem.mp hdm, hp⟩⟩)

theorem stepIn_app_define_name {v : Raw} (context : Context) (w : Raw) (i : Nat)
    (h : v.mentions 0 = true) :
    (Raw.app (.define v w) (.name i)).stepIn context true = none := by
  have hu : v.unfoldsOn true (.name i) = false := by
    cases hs : v.onSmallerParts with
    | false => simp [Raw.unfoldsOn, Raw.unfolds, hs]
    | true =>
        obtain ⟨p, hp⟩ :=
          List.exists_mem_of_ne_nil _ (descentPlaces_ne_nil (recursion_ne_nil h) hs)
        have : (v.descentPlaces.all fun p ↦ (Raw.name i).knownAt p) = false := by
          rw [List.all_eq_false]
          exact ⟨p, hp, by simp [knownAt_name]⟩
        simp [Raw.unfoldsOn, this]
  simp [Raw.stepIn, hu]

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
