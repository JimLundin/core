import Reference.Staging

namespace Core

namespace Effects

def finish : Raw := .fn (.app .first (.name 0))

def perform : Raw := .fn (.app .second (.pair (.name 0) finish))

def sequenceBody : Raw :=
  .fnPair (.app
    (.block (.fn (.app (.name 1) (.name 0)))
      (.fnPair (.app .second (.pair (.name 1)
        (.fn (.app (.name 5) (.pair (.app (.name 1) (.name 0)) (.name 3))))))))
    (.name 1))

def sequence : Raw := .define sequenceBody sequenceBody

def handleBody : Raw :=
  .fnPair (.app
    (.block (.fn (.app (.name 2) (.app .first (.name 0))))
      (.fnPair (.app (.name 3) (.app .second (.pair (.name 1)
        (.fn (.app (.name 5) (.pair (.name 4) (.app (.name 1) (.name 0))))))))))
    (.name 0))

def handle : Raw := .define handleBody handleBody

def handleFirstBody : Raw :=
  .fnPair (.app
    (.block (.fn (.app (.name 2) (.app .first (.name 0))))
      (.fnPair (.app
        (.block
          (.fn (.app (.name 4) (.app .second (.pair (.name 0)
            (.fn (.app (.name 6) (.pair (.name 5) (.app (.name 2) (.name 0)))))))))
          (.fn (.app .second (.pair (.name 0)
            (.fn (.app (.name 6) (.pair (.name 5) (.app (.name 2) (.name 0)))))))))
        (.name 1))))
    (.name 0))

def handleFirst : Raw := .define handleFirstBody handleFirstBody

def otherwise (b : Raw) : Raw := .block (.fn (.name 0)) (.fnPair ((b.lift 0).lift 0))

theorem finish_closed : finish.Closed := by
  constructor <;> intro c <;> (try intro x) <;> simp [finish, Raw.lift, Raw.subst]

theorem sequence_closed : sequence.Closed := by
  constructor <;> intro c <;> (try intro x) <;> simp [sequence, sequenceBody, Raw.lift, Raw.subst]

theorem handle_closed : handle.Closed := by
  constructor <;> intro c <;> (try intro x) <;> simp [handle, handleBody, Raw.lift, Raw.subst]

theorem handleFirst_closed : handleFirst.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [handleFirst, handleFirstBody, Raw.lift, Raw.subst]

@[simp] theorem finish_subst (j : Nat) (x : Raw) : finish.subst j x = finish := finish_closed.2 j x

@[simp] theorem sequence_lift (c : Nat) : sequence.lift c = sequence := sequence_closed.1 c

@[simp] theorem sequence_subst (j : Nat) (x : Raw) : sequence.subst j x = sequence :=
  sequence_closed.2 j x

@[simp] theorem handle_lift (c : Nat) : handle.lift c = handle := handle_closed.1 c

@[simp] theorem handle_subst (j : Nat) (x : Raw) : handle.subst j x = handle := handle_closed.2 j x

@[simp] theorem handleFirst_lift (c : Nat) : handleFirst.lift c = handleFirst :=
  handleFirst_closed.1 c

@[simp] theorem handleFirst_subst (j : Nat) (x : Raw) : handleFirst.subst j x = handleFirst :=
  handleFirst_closed.2 j x

def sequenceStep : Raw :=
  .fnPair (.app
    (.block (.fn (.app (.name 1) (.name 0)))
      (.fnPair (.app .second (.pair (.name 1)
        (.fn (.app sequence (.pair (.app (.name 1) (.name 0)) (.name 3))))))))
    (.name 1))

def handleStep : Raw :=
  .fnPair (.app
    (.block (.fn (.app (.name 2) (.app .first (.name 0))))
      (.fnPair (.app (.name 3) (.app .second (.pair (.name 1)
        (.fn (.app handle (.pair (.name 4) (.app (.name 1) (.name 0))))))))))
    (.name 0))

def handleFirstStep : Raw :=
  .fnPair (.app
    (.block (.fn (.app (.name 2) (.app .first (.name 0))))
      (.fnPair (.app
        (.block
          (.fn (.app (.name 4) (.app .second (.pair (.name 0)
            (.fn (.app handleFirst (.pair (.name 5) (.app (.name 2) (.name 0)))))))))
          (.fn (.app .second (.pair (.name 0)
            (.fn (.app handleFirst (.pair (.name 5) (.app (.name 2) (.name 0)))))))))
        (.name 1))))
    (.name 0))

theorem sequence_unfold (x : Raw) : Red (.app sequence x) (.app sequenceStep x) :=
  .inAppFn (.unfold rfl)

theorem handle_unfold (x : Raw) : Red (.app handle x) (.app handleStep x) :=
  .inAppFn (.unfold rfl)

theorem handleFirst_unfold (x : Raw) : Red (.app handleFirst x) (.app handleFirstStep x) :=
  .inAppFn (.unfold rfl)

theorem E1 (u : Raw) (hu : u.isValue = true) :
    Red (.app perform u) (.app .second (.pair u finish)) := by
  refine Red.apply rfl hu ?_
  simp [perform, Raw.apply, Raw.subst]

theorem sequence_finished (v rest : Raw) (hv : v.isValue = true) (hr : rest.isValue = true)
    (cv : v.Closed) (cr : rest.Closed) :
    Reds (.app sequence (.pair (.app .first v) rest)) (.app rest v) := by
  obtain ⟨lv, sv⟩ := cv
  obtain ⟨lr, sr⟩ := cr
  refine .step (sequence_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl hv rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

theorem E2 (u k rest : Raw) (hu : u.isValue = true) (hk : k.isValue = true)
    (hr : rest.isValue = true) (cu : u.Closed) (ck : k.Closed) (cr : rest.Closed) :
    Reds (.app sequence (.pair (.app .second (.pair u k)) rest))
      (.app .second (.pair u (.fn (.app sequence (.pair (.app k (.name 0)) rest))))) := by
  obtain ⟨lu, su⟩ := cu
  obtain ⟨lk, sk⟩ := ck
  obtain ⟨lr, sr⟩ := cr
  refine .step (sequence_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

theorem H1 (h v : Raw) (hh : h.isValue = true) (hv : v.isValue = true)
    (ch : h.Closed) (cv : v.Closed) :
    Reds (.app handle (.pair h (.app .first v))) (.app h (.app .first v)) := by
  obtain ⟨lh, sh⟩ := ch
  obtain ⟨lv, sv⟩ := cv
  refine .step (handle_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl hv rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

theorem H2 (h u k : Raw) (hh : h.isValue = true) (hu : u.isValue = true) (hk : k.isValue = true)
    (ch : h.Closed) (cu : u.Closed) (ck : k.Closed) :
    Reds (.app handle (.pair h (.app .second (.pair u k))))
      (.app h (.app .second (.pair u (.fn (.app handle (.pair h (.app k (.name 0)))))))) := by
  obtain ⟨lh, sh⟩ := ch
  obtain ⟨lu, su⟩ := cu
  obtain ⟨lk, sk⟩ := ck
  refine .step (handle_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

theorem H1_first (h v : Raw) (hh : h.isValue = true) (hv : v.isValue = true)
    (ch : h.Closed) (cv : v.Closed) :
    Reds (.app handleFirst (.pair h (.app .first v))) (.app h (.app .first v)) := by
  obtain ⟨lh, sh⟩ := ch
  obtain ⟨lv, sv⟩ := cv
  refine .step (handleFirst_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl hv rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

theorem H2_first (h e k : Raw) (hh : h.isValue = true) (he : e.isValue = true)
    (hk : k.isValue = true) (ch : h.Closed) (ce : e.Closed) (ck : k.Closed) :
    Reds (.app handleFirst (.pair h (.app .second (.pair (.app .first e) k))))
      (.app h (.app .second (.pair e
        (.fn (.app handleFirst (.pair h (.app k (.name 0)))))))) := by
  obtain ⟨lh, sh⟩ := ch
  obtain ⟨le, se⟩ := ce
  obtain ⟨lk, sk⟩ := ck
  refine .step (handleFirst_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl he rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

theorem H3 (h f k : Raw) (hh : h.isValue = true) (hf : f.isValue = true)
    (hk : k.isValue = true) (ch : h.Closed) (cf : f.Closed) (ck : k.Closed) :
    Reds (.app handleFirst (.pair h (.app .second (.pair (.app .second f) k))))
      (.app .second (.pair f (.fn (.app handleFirst (.pair h (.app k (.name 0))))))) := by
  obtain ⟨lh, sh⟩ := ch
  obtain ⟨lf, sf⟩ := cf
  obtain ⟨lk, sk⟩ := ck
  refine .step (handleFirst_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl hf rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

def reify (a : Raw) : Raw := .orElse (.app .first a) (.app .second (.pair .unit finish))

theorem otherwise_closed (b : Raw) (cb : b.Closed) : (otherwise b).Closed := by
  obtain ⟨lb, sb⟩ := cb
  constructor <;> intro c <;> (try intro x) <;> simp [otherwise, Raw.lift, Raw.subst, *]

theorem handle_arg (h : Raw) {a a' : Raw} (r : Reds a a') :
    Reds (.app handle (.pair h a)) (.app handle (.pair h a')) :=
  Reds.map (fun x => .app handle (.pair h x)) (fun r => .inAppArg (.inPairRight r)) r

theorem F1_handler_value (a b v : Raw) (r : Reds a v) (hv : v.isValue = true) (cv : v.Closed)
    (cb : b.Closed) :
    Reds (.orElse a b) v ∧ Reds (.app handle (.pair (otherwise b) (reify a))) v := by
  constructor
  · exact (Reds.map (fun x => .orElse x b) .inOrElseLeft r).trans (.single (.settled hv))
  · have r1 : Reds (reify a) (.app .first v) :=
      (Reds.map (fun x => .orElse (.app .first x) _) (fun r => .inOrElseLeft (.inAppArg r)) r).trans
        (.single (.settled (by simp [Raw.isValue, hv])))
    refine (handle_arg _ r1).trans ((H1 _ v rfl hv (otherwise_closed b cb) cv).trans ?_)
    refine .step (.apply rfl (by simp [Raw.isValue, hv]) rfl) ?_
    exact .step (.apply rfl hv rfl) (by simp [Raw.subst]; exact .refl _)

theorem F1_handler_fail (a b : Raw) (r : Reds a .fail) (cb : b.Closed) :
    Reds (.orElse a b) b ∧ Reds (.app handle (.pair (otherwise b) (reify a))) b := by
  constructor
  · exact (Reds.map (fun x => .orElse x b) .inOrElseLeft r).trans (.single .otherwise)
  · have r1 : Reds (reify a) (.app .second (.pair .unit finish)) :=
      (Reds.map (fun x => .orElse (.app .first x) _) (fun r => .inOrElseLeft (.inAppArg r)) r).trans
        (.step (.inOrElseLeft .failArg) (.single .otherwise))
    refine (handle_arg _ r1).trans ((H2 _ .unit finish rfl rfl rfl (otherwise_closed b cb)
      ⟨fun _ => rfl, fun _ _ => rfl⟩ finish_closed).trans ?_)
    refine .step (.apply rfl (by simp [Raw.isValue]) rfl) ?_
    refine .step (.apply rfl (by simp [Raw.isValue]) rfl) ?_
    simp [lift_subst]
    exact .refl _

end Effects

end Core
