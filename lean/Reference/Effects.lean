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

@[simp] theorem finish_lift (c : Nat) : finish.lift c = finish := finish_closed.1 c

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

theorem sequence_unfold {context : Context} (x : Raw) :
    Red context (.app sequence x) (.app sequenceStep x) :=
  .inAppFn (.unfold rfl)

theorem handle_unfold {context : Context} (x : Raw) :
    Red context (.app handle x) (.app handleStep x) :=
  .inAppFn (.unfold rfl)

theorem handleFirst_unfold {context : Context} (x : Raw) :
    Red context (.app handleFirst x) (.app handleFirstStep x) :=
  .inAppFn (.unfold rfl)

def Raw.lifts : Nat → Raw → Raw
  | 0, t => t
  | n + 1, t => (Raw.lifts n t).lift 0

theorem lifts_lift (n : Nat) : ∀ j, j ≤ n → ∀ t : Raw,
    (Raw.lifts n t).lift 0 = (Raw.lifts n t).lift j := by
  induction n with
  | zero => intro j h t; rw [Nat.le_zero.mp h]
  | succ n ih =>
      intro j h t
      cases j with
      | zero => rfl
      | succ j =>
          simp only [Raw.lifts]
          rw [lift_lift _ 0 j (Nat.zero_le j), ← ih j (by omega)]

theorem lifts_subst (n j : Nat) (h : j ≤ n) (t s : Raw) :
    (Raw.lifts (n + 1) t).subst j s = Raw.lifts n t := by
  simp only [Raw.lifts]
  rw [lifts_lift n j h, lift_subst_self]

@[simp] theorem lift2_subst1 (t s : Raw) : ((t.lift 0).lift 0).subst 1 s = t.lift 0 :=
  lifts_subst 1 1 (by omega) t s

@[simp] theorem lift3_subst2 (t s : Raw) :
    (((t.lift 0).lift 0).lift 0).subst 2 s = (t.lift 0).lift 0 := lifts_subst 2 2 (by omega) t s

@[simp] theorem lift4_subst3 (t s : Raw) :
    ((((t.lift 0).lift 0).lift 0).lift 0).subst 3 s = ((t.lift 0).lift 0).lift 0 :=
  lifts_subst 3 3 (by omega) t s

theorem lift_subst_name (t : Raw) : ∀ c, (t.lift (c + 1)).subst c (.name c) = t := by
  induction t with
  | name n =>
      intro c
      by_cases h : n < c + 1
      · by_cases h' : n = c
        · subst h'; simp [Raw.lift, Raw.subst]
        · have : ¬ n > c := by omega
          simp [Raw.lift, Raw.subst, h, h', this]
      · have h1 : ¬ n + 1 = c := by omega
        have h2 : n + 1 > c := by omega
        simp [Raw.lift, Raw.subst, h, h1, h2]
  | fn b ih => intro c; simp [Raw.lift, Raw.subst, ih (c + 1)]
  | fnPair b ih => intro c; simp [Raw.lift, Raw.subst, ih (c + 2)]
  | block f g ihf ihg => intro c; simp [Raw.lift, Raw.subst, ihf, ihg]
  | app f v ihf ihv => intro c; simp [Raw.lift, Raw.subst, ihf, ihv]
  | pair u v ihu ihv => intro c; simp [Raw.lift, Raw.subst, ihu, ihv]
  | define v b ihv ihb => intro c; simp [Raw.lift, Raw.subst, ihv (c + 1), ihb (c + 1)]
  | _ => intro c; simp [Raw.lift, Raw.subst]

theorem resume {context : Context} (b : Raw) :
    Red context (.app ((Raw.fn b).lift 0) (.name 0)) b := by
  refine .apply rfl rfl ?_
  simp [Raw.apply, Raw.lift, lift_subst_name b 0]

theorem red_perform {context : Context} (u : Raw) (hu : u.isValue = true) :
    Red context (.app perform u) (.app .second (.pair u finish)) := by
  refine Red.apply rfl hu ?_
  simp [perform, Raw.apply, Raw.subst]

theorem sequence_finished {context : Context} (v rest : Raw) (hv : v.isValue = true)
    (hr : rest.isValue = true) :
    Reds context (.app sequence (.pair (.app .first v) rest)) (.app rest v) := by
  refine .step (sequence_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl hv rfl) ?_
  simp [Raw.subst, lift_subst_self]
  exact .refl _

theorem sequence_request {context : Context} (u k rest : Raw) (hu : u.isValue = true)
    (hk : k.isValue = true) (hr : rest.isValue = true) :
    Reds context (.app sequence (.pair (.app .second (.pair u k)) rest))
      (.app .second (.pair u
        (.fn (.app sequence (.pair (.app (k.lift 0) (.name 0)) (rest.lift 0)))))) := by
  refine .step (sequence_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

theorem handle_finished {context : Context} (h v : Raw) (hh : h.isValue = true)
    (hv : v.isValue = true) :
    Reds context (.app handle (.pair h (.app .first v))) (.app h (.app .first v)) := by
  refine .step (handle_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, lift_subst_self, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl hv rfl) ?_
  simp [Raw.subst, lift_subst_self]
  exact .refl _

theorem handle_request {context : Context} (h u k : Raw) (hh : h.isValue = true)
    (hu : u.isValue = true) (hk : k.isValue = true) :
    Reds context (.app handle (.pair h (.app .second (.pair u k))))
      (.app h (.app .second (.pair u
        (.fn (.app handle (.pair (h.lift 0) (.app (k.lift 0) (.name 0)))))))) := by
  refine .step (handle_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, lift_subst_self, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, lift_subst_self, *]
  exact .refl _

theorem handleFirst_finished {context : Context} (h v : Raw) (hh : h.isValue = true)
    (hv : v.isValue = true) :
    Reds context (.app handleFirst (.pair h (.app .first v))) (.app h (.app .first v)) := by
  refine .step (handleFirst_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, lift_subst_self, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl hv rfl) ?_
  simp [Raw.subst, lift_subst_self]
  exact .refl _

theorem handleFirst_request_first {context : Context} (h e k : Raw) (hh : h.isValue = true)
    (he : e.isValue = true) (hk : k.isValue = true) :
    Reds context (.app handleFirst (.pair h (.app .second (.pair (.app .first e) k))))
      (.app h (.app .second (.pair e
        (.fn (.app handleFirst (.pair (h.lift 0) (.app (k.lift 0) (.name 0)))))))) := by
  refine .step (handleFirst_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, lift_subst_self, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl he rfl) ?_
  simp [Raw.subst, lift_subst_self, *]
  exact .refl _

theorem handleFirst_request_second {context : Context} (h f k : Raw) (hh : h.isValue = true)
    (hf : f.isValue = true) (hk : k.isValue = true) :
    Reds context (.app handleFirst (.pair h (.app .second (.pair (.app .second f) k))))
      (.app .second (.pair f
        (.fn (.app handleFirst (.pair (h.lift 0) (.app (k.lift 0) (.name 0))))))) := by
  refine .step (handleFirst_unfold _) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, Raw.lift, lift_subst_self, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  simp [Raw.subst, *]
  refine .step (.apply rfl (by simp [Raw.isValue, *]) rfl) ?_
  refine .step (.apply rfl hf rfl) ?_
  simp [Raw.subst, *]
  exact .refl _

def out : Raw := .block (.fn (.name 0)) .noArms

theorem handle_out_finished {context : Context} (v : Raw) (hv : v.isValue = true) :
    Reds context (.app handle (.pair out (.app .first v))) v := by
  refine (handle_finished out v rfl hv).trans ?_
  refine .step (.apply rfl (by simp [Raw.isValue, hv]) rfl) ?_
  exact .step (.apply rfl hv rfl) (by simp [Raw.subst]; exact .refl _)

theorem finish_handle_out {context : Context} (v : Raw) (hv : v.isValue = true) :
    Reds context (.app finish (.app handle (.pair out (.app .first v)))) (.app .first v) := by
  refine (Reds.map (Raw.app finish) .inAppArg (handle_out_finished v hv)).trans ?_
  refine .step (.apply rfl hv rfl) ?_
  simp [Raw.subst]
  exact .refl _

theorem handle_out_request {context : Context} (u k : Raw) (hu : u.isValue = true)
    (hk : k.isValue = true) (hw : u.waits = false) :
    Reds context (.app handle (.pair out (.app .second (.pair u k)))) .fail := by
  refine (handle_request out u k rfl hu hk).trans ?_
  refine .step (.apply rfl (by simp [Raw.isValue, hu]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue, hu]) ?_) (.refl _)
  simp [Raw.apply, Raw.waits, hw]

inductive IsRun : Raw → Prop where
  | finished {v : Raw} : v.isValue = true → IsRun (.app .first v)
  | asks {u b : Raw} : u.isValue = true → IsRun b → IsRun (.app .second (.pair u (.fn b)))

theorem IsRun.isValue {c : Raw} (h : IsRun c) : c.isValue = true := by
  cases h <;> simp [Raw.isValue, *]

theorem under_request {context : Context} (u : Raw) {b b' : Raw}
    (r : Reds ([] :: context) b b') :
    Reds context (.app .second (.pair u (.fn b))) (.app .second (.pair u (.fn b'))) :=
  Reds.map (fun x ↦ .app .second (.pair u (.fn x))) (fun r ↦ .inAppArg (.inPairRight (.inFn r))) r

theorem sequence_resume {context : Context} (u b rest : Raw) (hu : u.isValue = true)
    (hr : rest.isValue = true) :
    Reds context (.app sequence (.pair (.app .second (.pair u (.fn b))) rest))
      (.app .second (.pair u (.fn (.app sequence (.pair b (rest.lift 0)))))) :=
  (sequence_request u (.fn b) rest hu rfl hr).trans
    (under_request u (.single (.inAppArg (.inPairLeft (resume b)))))

theorem sequence_finish {c : Raw} (h : IsRun c) :
    ∀ context : Context, Reds context (.app sequence (.pair c finish)) c := by
  induction h with
  | finished hv =>
      intro context
      refine (sequence_finished _ finish hv rfl).trans ?_
      refine .step (.apply rfl hv rfl) ?_
      simp [Raw.subst]
      exact .refl _
  | asks hu _ ih =>
      intro context
      refine (sequence_resume _ _ finish hu rfl).trans ?_
      simp only [finish_lift]
      exact under_request _ (ih _)

theorem isValue_lift' (t : Raw) (c : Nat) (h : t.isValue = true) : (t.lift c).isValue = true := by
  rw [isValue_lift]; exact h

theorem sequence_assoc {c : Raw} (h : IsRun c) :
    ∀ (context : Context) (f g : Raw), f.isValue = true → g.isValue = true →
    ∃ d, Reds context (.app sequence (.pair (.app sequence (.pair c f)) g)) d ∧
      Reds context (.app sequence (.pair c
        (.fn (.app sequence (.pair (.app (f.lift 0) (.name 0)) (g.lift 0)))))) d := by
  induction h with
  | @finished v hv =>
      intro context f g hf hg
      refine ⟨.app sequence (.pair (.app f v) g), ?_, ?_⟩
      · exact Reds.map (fun x ↦ .app sequence (.pair x g)) (fun r ↦ .inAppArg (.inPairLeft r))
          (sequence_finished _ f hv hf)
      · refine (sequence_finished _ _ hv rfl).trans ?_
        refine .step (.apply rfl hv rfl) ?_
        simp [Raw.subst, lift_subst_self]
        exact .refl _
  | @asks u b hu _ ih =>
      intro context f g hf hg
      obtain ⟨d, h1, h2⟩ :=
        ih ([] :: context) (f.lift 0) (g.lift 0) (isValue_lift' f 0 hf) (isValue_lift' g 0 hg)
      refine ⟨.app .second (.pair u (.fn d)), ?_, ?_⟩
      · refine (Reds.map (fun x ↦ .app sequence (.pair x g)) (fun r ↦ .inAppArg (.inPairLeft r))
          (sequence_resume u b f hu hf)).trans ?_
        refine (sequence_resume u _ g hu hg).trans (under_request u h1)
      · refine (sequence_resume u b _ hu rfl).trans (under_request u ?_)
        have e : (Raw.fn (.app sequence (.pair (.app (f.lift 0) (.name 0)) (g.lift 0)))).lift 0 =
            .fn (.app sequence
              (.pair (.app ((f.lift 0).lift 0) (.name 0)) ((g.lift 0).lift 0))) := by
          simp [Raw.lift, lift_lift f 0 0 (Nat.le_refl 0), lift_lift g 0 0 (Nat.le_refl 0)]
        rw [e]
        exact h2

def test : Raw := .block (.fn (.app finish (.name 0))) (.fn (.app perform .unit))

theorem handle_arg {context : Context} (h : Raw) {a a' : Raw} (r : Reds context a a') :
    Reds context (.app handle (.pair h a)) (.app handle (.pair h a')) :=
  Reds.map (fun x ↦ .app handle (.pair h x)) (fun r ↦ .inAppArg (.inPairRight r)) r

theorem test_holds {context : Context} (u : Raw) (hu : u.isValue = true) :
    Reds context (.app test (.app .first u)) (.app .first u) := by
  refine .step (.apply rfl (by simp [Raw.isValue, hu]) rfl) ?_
  refine .step (.apply rfl hu rfl) ?_
  simp only [Raw.subst, finish]
  refine .step (.apply rfl hu rfl) ?_
  simp [Raw.subst]
  exact .refl _

theorem test_fails {context : Context} (u : Raw) (hu : u.isValue = true) :
    Reds context (.app test (.app .second u)) (.app .second (.pair .unit finish)) := by
  refine .step (.apply rfl (by simp [Raw.isValue, hu]) rfl) ?_
  refine .step (.apply rfl hu rfl) ?_
  simp only [Raw.subst, perform, finish]
  exact .single (red_perform .unit rfl)

theorem otherwise_test_holds {context : Context} (b u : Raw) (hu : u.isValue = true) :
    Reds context (.app handle (.pair (otherwise b) (.app test (.app .first u)))) u := by
  refine (handle_arg _ (test_holds u hu)).trans ((handle_finished _ u rfl hu).trans ?_)
  refine .step (.apply rfl (by simp [Raw.isValue, hu]) rfl) ?_
  exact .step (.apply rfl hu rfl) (by simp [Raw.subst]; exact .refl _)

theorem otherwise_test_fails {context : Context} (b u : Raw) (hu : u.isValue = true) :
    Reds context (.app handle (.pair (otherwise b) (.app test (.app .second u)))) b := by
  refine (handle_arg _ (test_fails u hu)).trans
    ((handle_request _ .unit finish rfl rfl rfl).trans ?_)
  refine .step (.apply rfl (by simp [Raw.isValue]) rfl) ?_
  refine .step (.apply rfl (by simp [Raw.isValue]) rfl) ?_
  simp [lift_subst_self]
  exact .refl _

end Effects

end Core
