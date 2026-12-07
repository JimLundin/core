import Reference.Staging

namespace Core

namespace Effects

def done (v : Raw) : Raw := .filled "Done" v

def requestOf (operation rest : Raw) : Raw :=
  .merge (.filled "operation" operation) (.filled "rest" rest)

def request (operation rest : Raw) : Raw := .filled "Ask" (requestOf operation rest)

def operationOf (q : Raw) : Raw := .app (.opened "operation" (.name 0)) q

def restOf (q : Raw) : Raw := .app (.opened "rest" (.name 0)) q

def answer (k reply : Raw) : Raw := .app k (.filled "reply" reply)

def runMap (whenDone whenAsked : Raw) : Raw :=
  .merge (.opened "Done" whenDone) (.opened "Ask" whenAsked)

@[simp] theorem done_lift (v : Raw) (c : Nat) : (done v).lift c = done (v.lift c) := rfl

@[simp] theorem done_subst (v : Raw) (j : Nat) (x : Raw) :
    (done v).subst j x = done (v.subst j x) := rfl

@[simp] theorem requestOf_lift (operation rest : Raw) (c : Nat) :
    (requestOf operation rest).lift c = requestOf (operation.lift c) (rest.lift c) := rfl

@[simp] theorem requestOf_subst (operation rest : Raw) (j : Nat) (x : Raw) :
    (requestOf operation rest).subst j x = requestOf (operation.subst j x) (rest.subst j x) :=
  rfl

@[simp] theorem request_lift (operation rest : Raw) (c : Nat) :
    (request operation rest).lift c = request (operation.lift c) (rest.lift c) := rfl

@[simp] theorem request_subst (operation rest : Raw) (j : Nat) (x : Raw) :
    (request operation rest).subst j x = request (operation.subst j x) (rest.subst j x) := rfl

@[simp] theorem operationOf_lift (q : Raw) (c : Nat) :
    (operationOf q).lift c = operationOf (q.lift c) := rfl

@[simp] theorem operationOf_subst (q : Raw) (j : Nat) (x : Raw) :
    (operationOf q).subst j x = operationOf (q.subst j x) := rfl

@[simp] theorem restOf_lift (q : Raw) (c : Nat) : (restOf q).lift c = restOf (q.lift c) := rfl

@[simp] theorem restOf_subst (q : Raw) (j : Nat) (x : Raw) :
    (restOf q).subst j x = restOf (q.subst j x) := rfl

@[simp] theorem answer_lift (k reply : Raw) (c : Nat) :
    (answer k reply).lift c = answer (k.lift c) (reply.lift c) := rfl

@[simp] theorem answer_subst (k reply : Raw) (j : Nat) (x : Raw) :
    (answer k reply).subst j x = answer (k.subst j x) (reply.subst j x) := rfl

theorem operationOf_requestOf (operation rest : Raw) :
    Reds (operationOf (requestOf operation rest)) operation :=
  projecting operation rest (by decide)

theorem restOf_requestOf (operation rest : Raw) :
    Reds (restOf (requestOf operation rest)) rest := by
  refine .step .distributeRight (.step (.inMergeLeft (.miss (by decide))) ?_)
  refine .step (.inMergeRight .meet) ?_
  simp only [Raw.subst, ite_true]
  exact .single .unitLeft

theorem runMap_done (whenDone whenAsked v : Raw) :
    Reds (.app (runMap whenDone whenAsked) (done v)) (whenDone.subst 0 v) :=
  choosing whenDone whenAsked v (by decide)

theorem runMap_request (whenDone whenAsked operation rest : Raw) :
    Reds (.app (runMap whenDone whenAsked) (request operation rest))
      (whenAsked.subst 0 (requestOf operation rest)) := by
  refine .step .distributeLeft (.step (.inMergeLeft (.miss (by decide))) ?_)
  exact .step (.inMergeRight .meet) (.single .unitLeft)

def finish : Raw := .opened "reply" (done (.name 0))

def perform : Raw := .opened "asked" (request (.name 0) finish)

def sequenceWith (self : Raw) : Raw :=
  .opened "run" (.opened "next" (.app
    (runMap (answer (.name 1) (.name 0))
      (request (operationOf (.name 0))
        (.opened "reply" (.app
          (.app self (.filled "run" (answer (restOf (.name 1)) (.name 0))))
          (.filled "next" (.name 2))))))
    (.name 1)))

def sequence : Raw := .define (sequenceWith (.name 4)) (sequenceWith (.name 4))

def sequenceOn (run next : Raw) : Raw :=
  .app (.app sequence (.filled "run" run)) (.filled "next" next)

def handleWith (self : Raw) : Raw :=
  .opened "run" (.opened "handler" (.app
    (runMap (.app (.name 1) (done (.name 0)))
      (.app (.name 1) (request (operationOf (.name 0))
        (.opened "reply" (.app
          (.app self (.filled "run" (answer (restOf (.name 1)) (.name 0))))
          (.filled "handler" (.name 2)))))))
    (.name 1)))

def handle : Raw := .define (handleWith (.name 4)) (handleWith (.name 4))

def handleOn (run handler : Raw) : Raw :=
  .app (.app handle (.filled "run" run)) (.filled "handler" handler)

def resumeWith (self : Raw) : Raw :=
  .opened "reply" (.app
    (.app self (.filled "run" (answer (restOf (.name 2)) (.name 0))))
    (.filled "handler" (.name 3)))

def handleFirstWith (self : Raw) : Raw :=
  .opened "run" (.opened "handler" (.app
    (runMap (.app (.name 1) (done (.name 0)))
      (.app
        (.merge
          (.opened "Here" (.app (.name 2) (request (.name 0) (resumeWith self))))
          (.opened "There" (request (.name 0) (resumeWith self))))
        (operationOf (.name 0))))
    (.name 1)))

def handleFirst : Raw := .define (handleFirstWith (.name 5)) (handleFirstWith (.name 5))

def handleFirstOn (run handler : Raw) : Raw :=
  .app (.app handleFirst (.filled "run" run)) (.filled "handler" handler)

@[simp] theorem finish_lift (c : Nat) : finish.lift c = finish := rfl

@[simp] theorem finish_subst (j : Nat) (x : Raw) : finish.subst j x = finish := rfl

@[simp] theorem perform_lift (c : Nat) : perform.lift c = perform := rfl

@[simp] theorem perform_subst (j : Nat) (x : Raw) : perform.subst j x = perform := rfl

theorem sequence_closed : sequence.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [sequence, sequenceWith, runMap, request, requestOf, operationOf, restOf, answer,
      Raw.lift, Raw.subst]

theorem handle_closed : handle.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [handle, handleWith, runMap, request, requestOf, operationOf, restOf, answer, done,
      Raw.lift, Raw.subst]

theorem handleFirst_closed : handleFirst.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [handleFirst, handleFirstWith, resumeWith, runMap, request, requestOf, operationOf, restOf,
      answer, done, Raw.lift, Raw.subst]

@[simp] theorem sequence_lift (c : Nat) : sequence.lift c = sequence := sequence_closed.1 c

@[simp] theorem sequence_subst (j : Nat) (x : Raw) : sequence.subst j x = sequence :=
  sequence_closed.2 j x

@[simp] theorem handle_lift (c : Nat) : handle.lift c = handle := handle_closed.1 c

@[simp] theorem handle_subst (j : Nat) (x : Raw) : handle.subst j x = handle :=
  handle_closed.2 j x

@[simp] theorem handleFirst_lift (c : Nat) : handleFirst.lift c = handleFirst :=
  handleFirst_closed.1 c

@[simp] theorem handleFirst_subst (j : Nat) (x : Raw) : handleFirst.subst j x = handleFirst :=
  handleFirst_closed.2 j x

theorem sequence_unfold (x : Raw) : Red (.app sequence x) (.app (sequenceWith sequence) x) := by
  have h : (sequenceWith (.name 4)).subst 0 sequence = sequenceWith sequence := by
    simp [sequenceWith, runMap, Raw.subst]
  exact h ▸ .inAppFunction .unfold

theorem handle_unfold (x : Raw) : Red (.app handle x) (.app (handleWith handle) x) := by
  have h : (handleWith (.name 4)).subst 0 handle = handleWith handle := by
    simp [handleWith, runMap, Raw.subst]
  exact h ▸ .inAppFunction .unfold

theorem handleFirst_unfold (x : Raw) :
    Red (.app handleFirst x) (.app (handleFirstWith handleFirst) x) := by
  have h : (handleFirstWith (.name 5)).subst 0 handleFirst = handleFirstWith handleFirst := by
    simp [handleFirstWith, resumeWith, runMap, Raw.subst]
  exact h ▸ .inAppFunction .unfold

theorem sequence_finished (v next : Raw) :
    Reds (sequenceOn (done v) next) (answer next v) := by
  refine .step (.inAppFunction (sequence_unfold _)) ?_
  refine .step (.inAppFunction .meet) ?_
  refine .step .meet ?_
  simp [runMap, Raw.subst, lift_subst_self]
  refine (runMap_done _ _ v).trans ?_
  simp [Raw.subst, lift_subst_self]
  exact .refl _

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

@[simp] theorem lift_lift_subst_one (t s : Raw) : ((t.lift 0).lift 0).subst 1 s = t.lift 0 :=
  lifts_subst 1 1 (by omega) t s

@[simp] theorem lift_lift_lift_subst_two (t s : Raw) :
    (((t.lift 0).lift 0).lift 0).subst 2 s = (t.lift 0).lift 0 :=
  lifts_subst 2 2 (by omega) t s

@[simp] theorem lift_lift_lift_lift_subst_three (t s : Raw) :
    ((((t.lift 0).lift 0).lift 0).lift 0).subst 3 s = ((t.lift 0).lift 0).lift 0 :=
  lifts_subst 3 3 (by omega) t s

theorem red_request_operation {operation operation' : Raw} (rest : Raw)
    (h : Red operation operation') : Red (request operation rest) (request operation' rest) :=
  .inFilled (.inMergeLeft (.inFilled h))

theorem reds_request_operation {operation operation' : Raw} (rest : Raw)
    (h : Reds operation operation') : Reds (request operation rest) (request operation' rest) :=
  Reds.map (request · rest) (red_request_operation rest) h

theorem red_request_rest (operation : Raw) {rest rest' : Raw} (h : Red rest rest') :
    Red (request operation rest) (request operation rest') :=
  .inFilled (.inMergeRight (.inFilled h))

theorem reds_request_rest (operation : Raw) {rest rest' : Raw} (h : Reds rest rest') :
    Reds (request operation rest) (request operation rest') :=
  Reds.map (request operation) (red_request_rest operation) h

theorem reds_resume_run (self other : Raw) {k k' : Raw} (h : Reds k k') :
    Reds (.opened "reply" (.app (.app self (.filled "run" (answer k (.name 0)))) other))
      (.opened "reply" (.app (.app self (.filled "run" (answer k' (.name 0)))) other)) :=
  Reds.map (fun x ↦ .opened "reply" (.app (.app self (.filled "run" (answer x (.name 0)))) other))
    (fun r ↦ .inOpened (.inAppFunction (.inAppArgument (.inFilled (.inAppFunction r))))) h

theorem red_perform (u : Raw) : Red (.app perform (.filled "asked" u)) (request u finish) := by
  have h : (request (.name 0) finish).subst 0 u = request u finish := by simp [Raw.subst]
  exact h ▸ .meet

theorem sequence_request (u k next : Raw) :
    Reds (sequenceOn (request u k) next)
      (request u (.opened "reply" (.app
        (.app sequence (.filled "run" (answer (k.lift 0) (.name 0))))
        (.filled "next" (next.lift 0))))) := by
  refine .step (.inAppFunction (sequence_unfold _)) ?_
  refine .step (.inAppFunction .meet) ?_
  refine .step .meet ?_
  simp [runMap, Raw.subst, lift_subst_self]
  refine (runMap_request _ _ u k).trans ?_
  simp [Raw.subst]
  refine (reds_request_operation _ (operationOf_requestOf u k)).trans ?_
  exact reds_request_rest u (reds_resume_run _ _ (restOf_requestOf _ _))

theorem handle_finished (v h : Raw) : Reds (handleOn (done v) h) (.app h (done v)) := by
  refine .step (.inAppFunction (handle_unfold _)) ?_
  refine .step (.inAppFunction .meet) ?_
  refine .step .meet ?_
  simp [runMap, Raw.subst, lift_subst_self]
  refine (runMap_done _ _ v).trans ?_
  simp [Raw.subst, lift_subst_self]
  exact .refl _

theorem handle_request (u k h : Raw) :
    Reds (handleOn (request u k) h)
      (.app h (request u (.opened "reply" (.app
        (.app handle (.filled "run" (answer (k.lift 0) (.name 0))))
        (.filled "handler" (h.lift 0)))))) := by
  refine .step (.inAppFunction (handle_unfold _)) ?_
  refine .step (.inAppFunction .meet) ?_
  refine .step .meet ?_
  simp [runMap, Raw.subst, lift_subst_self]
  refine (runMap_request _ _ u k).trans ?_
  simp [Raw.subst, lift_subst_self]
  refine Reds.map (Raw.app h) .inAppArgument ?_
  refine (reds_request_operation _ (operationOf_requestOf u k)).trans ?_
  exact reds_request_rest u (reds_resume_run _ _ (restOf_requestOf _ _))

theorem handleFirst_finished (v h : Raw) :
    Reds (handleFirstOn (done v) h) (.app h (done v)) := by
  refine .step (.inAppFunction (handleFirst_unfold _)) ?_
  refine .step (.inAppFunction .meet) ?_
  refine .step .meet ?_
  simp [runMap, Raw.subst, lift_subst_self]
  refine (runMap_done _ _ v).trans ?_
  simp [Raw.subst, lift_subst_self]
  exact .refl _

theorem handleFirst_request_here (e k h : Raw) :
    Reds (handleFirstOn (request (.filled "Here" e) k) h)
      (.app h (request e (.opened "reply" (.app
        (.app handleFirst (.filled "run" (answer (k.lift 0) (.name 0))))
        (.filled "handler" (h.lift 0)))))) := by
  refine .step (.inAppFunction (handleFirst_unfold _)) ?_
  refine .step (.inAppFunction .meet) ?_
  refine .step .meet ?_
  simp [runMap, Raw.subst, lift_subst_self]
  refine (runMap_request _ _ _ k).trans ?_
  simp [resumeWith, Raw.subst, Raw.lift]
  refine (Reds.map (Raw.app _) .inAppArgument (operationOf_requestOf _ k)).trans ?_
  refine (choosing _ _ e (by decide)).trans ?_
  simp [Raw.subst, lift_subst_self]
  exact Reds.map (Raw.app h) .inAppArgument
    (reds_request_rest e (reds_resume_run _ _ (restOf_requestOf _ _)))

theorem handleFirst_request_there (f k h : Raw) :
    Reds (handleFirstOn (request (.filled "There" f) k) h)
      (request f (.opened "reply" (.app
        (.app handleFirst (.filled "run" (answer (k.lift 0) (.name 0))))
        (.filled "handler" (h.lift 0))))) := by
  refine .step (.inAppFunction (handleFirst_unfold _)) ?_
  refine .step (.inAppFunction .meet) ?_
  refine .step .meet ?_
  simp [runMap, Raw.subst, lift_subst_self]
  refine (runMap_request _ _ _ k).trans ?_
  simp [resumeWith, Raw.subst, Raw.lift]
  refine (Reds.map (Raw.app _) .inAppArgument (operationOf_requestOf _ k)).trans ?_
  refine .step .distributeLeft (.step (.inMergeLeft (.miss (by decide))) ?_)
  refine .step (.inMergeRight .meet) (.step .unitLeft ?_)
  simp [Raw.subst]
  exact reds_request_rest f (reds_resume_run _ _ (restOf_requestOf _ _))

def out : Raw := .opened "Done" (.name 0)

theorem handle_out_finished (v : Raw) : Reds (handleOn (done v) out) v := by
  refine (handle_finished v out).trans ?_
  refine .single ?_
  have h : (Raw.name 0).subst 0 v = v := by simp [Raw.subst]
  exact h ▸ .meet

theorem finish_handle_out (v : Raw) :
    Reds (answer finish (handleOn (done v) out)) (done v) := by
  refine (Reds.map (fun x ↦ answer finish x) (fun r ↦ .inAppArgument (.inFilled r))
    (handle_out_finished v)).trans (.step .meet ?_)
  simp [Raw.subst]
  exact .refl _

theorem handle_out_request (u k : Raw) : Reds (handleOn (request u k) out) .empty :=
  (handle_request u k out).trans (.single (.miss (by decide)))

inductive IsRun : Raw → Prop where
  | finished {v : Raw} : v.isValue = true → IsRun (done v)
  | asks {u b : Raw} : u.isValue = true → IsRun b → IsRun (request u (.opened "reply" b))

theorem IsRun.isValue {c : Raw} (h : IsRun c) : c.isValue = true := by
  cases h <;> simp [Raw.isValue, done, request, requestOf, *]

theorem lift_subst_name (t : Raw) : ∀ c, (t.lift (c + 1)).subst c (.name c) = t := by
  induction t with
  | name n =>
      intro c
      by_cases h : n < c + 1
      · by_cases h' : n = c
        · subst h'
          simp [Raw.lift, Raw.subst]
        · have : ¬ n > c := by omega
          simp [Raw.lift, Raw.subst, h, h', this]
      · have h1 : ¬ n + 1 = c := by omega
        have h2 : n + 1 > c := by omega
        simp [Raw.lift, Raw.subst, h, h1, h2]
  | filled label u ih => intro c; simp [Raw.lift, Raw.subst, ih]
  | opened label b ih => intro c; simp [Raw.lift, Raw.subst, ih (c + 1)]
  | merge u v ihu ihv => intro c; simp [Raw.lift, Raw.subst, ihu, ihv]
  | app f v ihf ihv => intro c; simp [Raw.lift, Raw.subst, ihf, ihv]
  | define v b ihv ihb => intro c; simp [Raw.lift, Raw.subst, ihv (c + 1), ihb (c + 1)]
  | empty => intro c; simp [Raw.lift, Raw.subst]

theorem resume (b : Raw) : Red (answer ((Raw.opened "reply" b).lift 0) (.name 0)) b := by
  have r : Red (answer (.opened "reply" (b.lift 1)) (.name 0)) ((b.lift 1).subst 0 (.name 0)) :=
    .meet
  rwa [lift_subst_name b 0] at r

theorem sequence_resume (u b next : Raw) :
    Reds (sequenceOn (request u (.opened "reply" b)) next)
      (request u (.opened "reply" (sequenceOn b (next.lift 0)))) :=
  (sequence_request u _ next).trans
    (reds_request_rest u (.single (.inOpened (.inAppFunction (.inAppArgument
      (.inFilled (resume b)))))))

theorem sequence_finish {c : Raw} (h : IsRun c) : Reds (sequenceOn c finish) c := by
  induction h with
  | @finished v _ =>
      refine (sequence_finished v finish).trans (.step .meet ?_)
      simp [Raw.subst]
      exact .refl _
  | @asks u b _ _ ih =>
      refine (sequence_resume u b finish).trans ?_
      simp only [finish_lift]
      exact reds_request_rest u (Reds.map (Raw.opened _) .inOpened ih)

theorem sequenceOn_run {a a' : Raw} (next : Raw) (r : Reds a a') :
    Reds (sequenceOn a next) (sequenceOn a' next) :=
  Reds.map (sequenceOn · next) (fun r ↦ .inAppFunction (.inAppArgument (.inFilled r))) r

theorem sequence_assoc {c : Raw} (h : IsRun c) :
    ∀ f g : Raw, ∃ d, Reds (sequenceOn (sequenceOn c f) g) d ∧
      Reds (sequenceOn c
        (.opened "reply" (sequenceOn (answer (f.lift 0) (.name 0)) (g.lift 0)))) d := by
  induction h with
  | @finished v _ =>
      intro f g
      refine ⟨sequenceOn (answer f v) g, sequenceOn_run g (sequence_finished v f), ?_⟩
      refine (sequence_finished v _).trans (.step .meet ?_)
      simp [sequenceOn, Raw.subst, lift_subst_self]
      exact .refl _
  | @asks u b _ _ ih =>
      intro f g
      obtain ⟨d, h1, h2⟩ := ih (f.lift 0) (g.lift 0)
      refine ⟨request u (.opened "reply" d), ?_, ?_⟩
      · refine (sequenceOn_run g (sequence_resume u b f)).trans ?_
        exact (sequence_resume u _ g).trans
          (reds_request_rest u (Reds.map (Raw.opened _) .inOpened h1))
      · refine (sequence_resume u b _).trans
          (reds_request_rest u (Reds.map (Raw.opened _) .inOpened ?_))
        have e : (Raw.opened "reply"
            (sequenceOn (answer (f.lift 0) (.name 0)) (g.lift 0))).lift 0 =
            .opened "reply"
              (sequenceOn (answer ((f.lift 0).lift 0) (.name 0)) ((g.lift 0).lift 0)) := by
          simp [sequenceOn, Raw.lift, lift_lift f 0 0 (Nat.le_refl 0),
            lift_lift g 0 0 (Nat.le_refl 0)]
        rw [e]
        exact h2

def fail : Raw := .filled "Fail" .empty

def test : Raw :=
  .merge (.opened "No" (.app perform (.filled "asked" fail))) (.opened "Yes" (done (.name 0)))

theorem handle_run {a a' : Raw} (h : Raw) (r : Reds a a') :
    Reds (handleOn a h) (handleOn a' h) :=
  Reds.map (handleOn · h) (fun r ↦ .inAppFunction (.inAppArgument (.inFilled r))) r

theorem test_holds (u : Raw) : Reds (.app test (.filled "Yes" u)) (done u) := by
  refine .step .distributeLeft (.step (.inMergeLeft (.miss (by decide))) ?_)
  refine .step (.inMergeRight .meet) (.step .unitLeft ?_)
  simp [Raw.subst]
  exact .refl _

theorem test_fails (u : Raw) : Reds (.app test (.filled "No" u)) (request fail finish) := by
  refine (choosing _ _ u (by decide)).trans ?_
  simp only [Raw.subst, perform_subst]
  exact .single (red_perform fail)

def otherwise (b : Raw) : Raw := runMap (.name 0) (b.lift 0)

theorem otherwise_test_holds (b u : Raw) :
    Reds (handleOn (.app test (.filled "Yes" u)) (otherwise b)) u := by
  refine (handle_run _ (test_holds u)).trans ((handle_finished u _).trans ?_)
  refine (runMap_done _ _ u).trans ?_
  simp [Raw.subst]
  exact .refl _

theorem otherwise_test_fails (b u : Raw) :
    Reds (handleOn (.app test (.filled "No" u)) (otherwise b)) b := by
  refine (handle_run _ (test_fails u)).trans ((handle_request fail finish _).trans ?_)
  refine (runMap_request _ _ _ _).trans ?_
  simp [lift_subst_self]
  exact .refl _

end Effects

end Core
