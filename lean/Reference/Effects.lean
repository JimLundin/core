import Reference.Staging

namespace Core

@[simp] theorem lift_zero_lift (t : Raw) (c : Nat) : (t.lift 0).lift (c + 1) = (t.lift c).lift 0 :=
  lift_lift t 0 c (Nat.zero_le c)

@[simp] theorem lift_zero_subst (t : Raw) (j : Nat) (s : Raw) :
    (t.lift 0).subst (j + 1) (s.lift 0) = (t.subst j s).lift 0 :=
  lift_subst_lo t 0 j s (Nat.zero_le j)

@[simp] theorem lift_zero_subst_zero (t s : Raw) : (t.lift 0).subst 0 s = t :=
  lift_subst_self t 0 s

namespace Effects

def holding (label : String) (value : Raw) : Raw := .filled label (value.lift 0)

@[simp] theorem holding_lift (label : String) (value : Raw) (c : Nat) :
    (holding label value).lift c = holding label (value.lift c) := by
  simp [holding, Raw.lift]

@[simp] theorem holding_subst (label : String) (value : Raw) (j : Nat) (s : Raw) :
    (holding label value).subst j s = holding label (value.subst j s) := by
  simp [holding, Raw.subst]

theorem red_holding (label : String) (body value : Raw) :
    Red (.meet (.opened label body) (holding label value)) (body.subst 0 value) := by
  have h := Red.fill (label := label) (body := body) (content := value.lift 0)
  rwa [Raw.unrolled, lift_zero_subst_zero] at h

theorem red_holding_exchanged (label : String) (body value : Raw) :
    Red (.meet (holding label value) (.opened label body)) (body.subst 0 value) := by
  have h := Red.fillExchanged (label := label) (body := body) (content := value.lift 0)
  rwa [Raw.unrolled, lift_zero_subst_zero] at h

theorem red_holding_miss_exchanged {label other : String} (body value : Raw) (h : other ≠ label) :
    Red (.meet (holding other value) (.opened label body)) .empty :=
  .missExchanged h

theorem red_holding_miss {label other : String} (body value : Raw) (h : other ≠ label) :
    Red (.meet (.opened label body) (holding other value)) .empty :=
  .miss h

def done (value : Raw) : Raw := holding "Done" value

def requestOf (operation rest : Raw) : Raw :=
  .merge (holding "operation" operation) (holding "rest" rest)

def request (operation rest : Raw) : Raw := holding "Ask" (requestOf operation rest)

def operationOf (record : Raw) : Raw := .meet (.opened "operation" (.name 0)) record

def restOf (record : Raw) : Raw := .meet (.opened "rest" (.name 0)) record

def answer (continuation reply : Raw) : Raw := .meet continuation (holding "reply" reply)

def runMap (whenDone whenAsked : Raw) : Raw :=
  .merge (.opened "Done" whenDone) (.opened "Ask" whenAsked)

@[simp] theorem done_lift (value : Raw) (c : Nat) : (done value).lift c = done (value.lift c) := by
  simp [done]

@[simp] theorem done_subst (value : Raw) (j : Nat) (s : Raw) :
    (done value).subst j s = done (value.subst j s) := by
  simp [done]

@[simp] theorem requestOf_lift (operation rest : Raw) (c : Nat) :
    (requestOf operation rest).lift c = requestOf (operation.lift c) (rest.lift c) := by
  simp [requestOf, Raw.lift]

@[simp] theorem requestOf_subst (operation rest : Raw) (j : Nat) (s : Raw) :
    (requestOf operation rest).subst j s = requestOf (operation.subst j s) (rest.subst j s) := by
  simp [requestOf, Raw.subst]

@[simp] theorem request_lift (operation rest : Raw) (c : Nat) :
    (request operation rest).lift c = request (operation.lift c) (rest.lift c) := by
  simp [request]

@[simp] theorem request_subst (operation rest : Raw) (j : Nat) (s : Raw) :
    (request operation rest).subst j s = request (operation.subst j s) (rest.subst j s) := by
  simp [request]

@[simp] theorem operationOf_lift (record : Raw) (c : Nat) :
    (operationOf record).lift c = operationOf (record.lift c) := by
  simp [operationOf, Raw.lift]

@[simp] theorem operationOf_subst (record : Raw) (j : Nat) (s : Raw) :
    (operationOf record).subst j s = operationOf (record.subst j s) := by
  simp [operationOf, Raw.subst]

@[simp] theorem restOf_lift (record : Raw) (c : Nat) :
    (restOf record).lift c = restOf (record.lift c) := by
  simp [restOf, Raw.lift]

@[simp] theorem restOf_subst (record : Raw) (j : Nat) (s : Raw) :
    (restOf record).subst j s = restOf (record.subst j s) := by
  simp [restOf, Raw.subst]

@[simp] theorem answer_lift (continuation reply : Raw) (c : Nat) :
    (answer continuation reply).lift c = answer (continuation.lift c) (reply.lift c) := by
  simp [answer, Raw.lift]

@[simp] theorem answer_subst (continuation reply : Raw) (j : Nat) (s : Raw) :
    (answer continuation reply).subst j s = answer (continuation.subst j s) (reply.subst j s) := by
  simp [answer, Raw.subst]

@[simp] theorem runMap_lift (whenDone whenAsked : Raw) (c : Nat) :
    (runMap whenDone whenAsked).lift c = runMap (whenDone.lift (c + 1)) (whenAsked.lift (c + 1)) :=
  rfl

@[simp] theorem runMap_subst (whenDone whenAsked : Raw) (j : Nat) (s : Raw) :
    (runMap whenDone whenAsked).subst j s =
      runMap (whenDone.subst (j + 1) (s.lift 0)) (whenAsked.subst (j + 1) (s.lift 0)) :=
  rfl

theorem operationOf_requestOf (operation rest : Raw) :
    Reds (operationOf (requestOf operation rest)) operation := by
  refine .step .distributeRight (.step (.inMergeLeft (red_holding _ _ _)) ?_)
  refine .step (.inMergeRight (red_holding_miss _ _ (by decide))) ?_
  simp only [Raw.subst, ite_true]
  exact .single .unitRight

theorem restOf_requestOf (operation rest : Raw) :
    Reds (restOf (requestOf operation rest)) rest := by
  refine .step .distributeRight (.step (.inMergeLeft (red_holding_miss _ _ (by decide))) ?_)
  refine .step (.inMergeRight (red_holding _ _ _)) ?_
  simp only [Raw.subst, ite_true]
  exact .single .unitLeft

theorem runMap_done (whenDone whenAsked value : Raw) :
    Reds (.meet (runMap whenDone whenAsked) (done value)) (whenDone.subst 0 value) := by
  refine .step .distributeLeft (.step (.inMergeLeft (red_holding _ _ _)) ?_)
  refine .step (.inMergeRight (red_holding_miss _ _ (by decide))) ?_
  exact .single .unitRight

theorem runMap_request (whenDone whenAsked operation rest : Raw) :
    Reds (.meet (runMap whenDone whenAsked) (request operation rest))
      (whenAsked.subst 0 (requestOf operation rest)) := by
  refine .step .distributeLeft (.step (.inMergeLeft (red_holding_miss _ _ (by decide))) ?_)
  exact .step (.inMergeRight (red_holding _ _ _)) (.single .unitLeft)

theorem done_runMap (whenDone whenAsked value : Raw) :
    Reds (.meet (done value) (runMap whenDone whenAsked)) (whenDone.subst 0 value) := by
  refine .step .distributeRight (.step (.inMergeLeft (red_holding_exchanged _ _ _)) ?_)
  refine .step (.inMergeRight (red_holding_miss_exchanged _ _ (by decide))) ?_
  exact .single .unitRight

theorem request_runMap (whenDone whenAsked operation rest : Raw) :
    Reds (.meet (request operation rest) (runMap whenDone whenAsked))
      (whenAsked.subst 0 (requestOf operation rest)) := by
  refine .step .distributeRight
    (.step (.inMergeLeft (red_holding_miss_exchanged _ _ (by decide))) ?_)
  exact .step (.inMergeRight (red_holding_exchanged _ _ _)) (.single .unitLeft)

def finish : Raw := .opened "reply" (done (.name 0))

def perform : Raw := .opened "asked" (request (.name 0) finish)

@[simp] theorem finish_lift (c : Nat) : finish.lift c = finish := by
  simp [finish, Raw.lift]

@[simp] theorem finish_subst (j : Nat) (s : Raw) : finish.subst j s = finish := by
  simp [finish, Raw.subst]

@[simp] theorem perform_lift (c : Nat) : perform.lift c = perform := by
  simp [perform, Raw.lift]

@[simp] theorem perform_subst (j : Nat) (s : Raw) : perform.subst j s = perform := by
  simp [perform, Raw.subst]

def resumeIn (loop : Raw) : Raw :=
  .opened "reply" (.meet loop (answer (restOf (.name 1)) (.name 0)))

@[simp] theorem resumeIn_lift (loop : Raw) (c : Nat) :
    (resumeIn loop).lift (c + 1) = resumeIn (loop.lift (c + 2)) := by
  simp [resumeIn, Raw.lift]

@[simp] theorem resumeIn_subst (loop : Raw) (j : Nat) (s : Raw) :
    (resumeIn loop).subst (j + 1) (s.lift 0) =
      resumeIn (loop.subst (j + 2) ((s.lift 0).lift 0)) := by
  simp [resumeIn, Raw.subst]

def sequenceArms (next : Raw) : Raw :=
  runMap (answer ((next.lift 0).lift 0) (.name 0))
    (request (operationOf (.name 0)) (resumeIn (.name 2)))

def handleArms (handler : Raw) : Raw :=
  runMap (.meet ((handler.lift 0).lift 0) (done (.name 0)))
    (.meet ((handler.lift 0).lift 0) (request (operationOf (.name 0)) (resumeIn (.name 2))))

def handleFirstArms (handler : Raw) : Raw :=
  runMap (.meet ((handler.lift 0).lift 0) (done (.name 0)))
    (.meet
      (.merge
        (.opened "Here"
          (.meet (((handler.lift 0).lift 0).lift 0)
            (request (.name 0) ((resumeIn (.name 2)).lift 0))))
        (.opened "There" (request (.name 0) ((resumeIn (.name 2)).lift 0))))
      (operationOf (.name 0)))

@[simp] theorem sequenceArms_lift (next : Raw) (c : Nat) :
    (sequenceArms next).lift (c + 1) = sequenceArms (next.lift c) := by
  simp [sequenceArms, Raw.lift]

@[simp] theorem sequenceArms_subst (next : Raw) (j : Nat) (s : Raw) :
    (sequenceArms next).subst (j + 1) (s.lift 0) = sequenceArms (next.subst j s) := by
  have h : ¬ j + 1 + 2 < 2 := by omega
  simp [sequenceArms, Raw.subst, h]

@[simp] theorem handleArms_lift (handler : Raw) (c : Nat) :
    (handleArms handler).lift (c + 1) = handleArms (handler.lift c) := by
  simp [handleArms, Raw.lift]

@[simp] theorem handleArms_subst (handler : Raw) (j : Nat) (s : Raw) :
    (handleArms handler).subst (j + 1) (s.lift 0) = handleArms (handler.subst j s) := by
  have h : ¬ j + 1 + 2 < 2 := by omega
  simp [handleArms, Raw.subst, h]

@[simp] theorem handleFirstArms_lift (handler : Raw) (c : Nat) :
    (handleFirstArms handler).lift (c + 1) = handleFirstArms (handler.lift c) := by
  simp [handleFirstArms, Raw.lift]

@[simp] theorem handleFirstArms_subst (handler : Raw) (j : Nat) (s : Raw) :
    (handleFirstArms handler).subst (j + 1) (s.lift 0) = handleFirstArms (handler.subst j s) := by
  have h : ¬ j + 1 + 2 < 2 := by omega
  simp [handleFirstArms, Raw.subst, h]

def stepper (arms : Raw → Raw) (first second : String) : Raw :=
  .opened first (.opened second (.meet (Raw.held "loop" (arms (.name 0))) (.name 1)))

def sequence : Raw := stepper sequenceArms "run" "next"

def handle : Raw := stepper handleArms "run" "handler"

def handleFirst : Raw := stepper handleFirstArms "run" "handler"

def sequenceOn (run next : Raw) : Raw :=
  .meet (.meet sequence (holding "run" run)) (holding "next" next)

def handleOn (run handler : Raw) : Raw :=
  .meet (.meet handle (holding "run" run)) (holding "handler" handler)

def handleFirstOn (run handler : Raw) : Raw :=
  .meet (.meet handleFirst (holding "run" run)) (holding "handler" handler)

def sequenceLoopOn (run next : Raw) : Raw := .meet (Raw.held "loop" (sequenceArms next)) run

def handleLoopOn (run handler : Raw) : Raw := .meet (Raw.held "loop" (handleArms handler)) run

def handleFirstLoopOn (run handler : Raw) : Raw :=
  .meet (Raw.held "loop" (handleFirstArms handler)) run

@[simp] theorem sequenceLoopOn_lift (run next : Raw) (c : Nat) :
    (sequenceLoopOn run next).lift c = sequenceLoopOn (run.lift c) (next.lift c) := by
  simp [sequenceLoopOn, Raw.lift, held_lift]

@[simp] theorem sequenceLoopOn_subst (run next : Raw) (j : Nat) (s : Raw) :
    (sequenceLoopOn run next).subst j s = sequenceLoopOn (run.subst j s) (next.subst j s) := by
  simp [sequenceLoopOn, Raw.subst, held_subst]

@[simp] theorem handleLoopOn_lift (run handler : Raw) (c : Nat) :
    (handleLoopOn run handler).lift c = handleLoopOn (run.lift c) (handler.lift c) := by
  simp [handleLoopOn, Raw.lift, held_lift]

@[simp] theorem handleLoopOn_subst (run handler : Raw) (j : Nat) (s : Raw) :
    (handleLoopOn run handler).subst j s = handleLoopOn (run.subst j s) (handler.subst j s) := by
  simp [handleLoopOn, Raw.subst, held_subst]

@[simp] theorem handleFirstLoopOn_lift (run handler : Raw) (c : Nat) :
    (handleFirstLoopOn run handler).lift c =
      handleFirstLoopOn (run.lift c) (handler.lift c) := by
  simp [handleFirstLoopOn, Raw.lift, held_lift]

@[simp] theorem handleFirstLoopOn_subst (run handler : Raw) (j : Nat) (s : Raw) :
    (handleFirstLoopOn run handler).subst j s =
      handleFirstLoopOn (run.subst j s) (handler.subst j s) := by
  simp [handleFirstLoopOn, Raw.subst, held_subst]

theorem stepper_reds (arms : Raw → Raw) (first second : String)
    (arms_subst : ∀ t j s, (arms t).subst (j + 1) (s.lift 0) = arms (t.subst j s))
    (run other : Raw) :
    Reds (.meet (.meet (stepper arms first second) (holding first run)) (holding second other))
      (.meet (Raw.held "loop" (arms other)) run) := by
  refine .step (.inMeetLeft (red_holding _ _ _)) ?_
  refine .step ?_ (.refl _)
  have e : (Raw.opened second (.meet (Raw.held "loop" (arms (.name 0))) (.name 1))).subst 0 run =
      .opened second (.meet (Raw.held "loop" (arms (.name 0))) (run.lift 0)) := by
    simp [Raw.subst, held_subst, arms_subst]
  rw [e]
  have h := red_holding second (.meet (Raw.held "loop" (arms (.name 0))) (run.lift 0)) other
  simpa [Raw.subst, held_subst, arms_subst] using h

theorem sequenceOn_reds (run next : Raw) : Reds (sequenceOn run next) (sequenceLoopOn run next) :=
  stepper_reds sequenceArms "run" "next" sequenceArms_subst run next

theorem handleOn_reds (run handler : Raw) :
    Reds (handleOn run handler) (handleLoopOn run handler) :=
  stepper_reds handleArms "run" "handler" handleArms_subst run handler

theorem handleFirstOn_reds (run handler : Raw) :
    Reds (handleFirstOn run handler) (handleFirstLoopOn run handler) :=
  stepper_reds handleFirstArms "run" "handler" handleFirstArms_subst run handler

theorem sequence_closed : sequence.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [sequence, stepper, Raw.lift, Raw.subst, held_lift, held_subst]

theorem handle_closed : handle.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [handle, stepper, Raw.lift, Raw.subst, held_lift, held_subst]

theorem handleFirst_closed : handleFirst.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [handleFirst, stepper, Raw.lift, Raw.subst, held_lift, held_subst]

theorem loop_unrolls (content run : Raw) :
    Red (.meet (Raw.held "loop" content) run) (.meet (Raw.unrolled "loop" content) run) := by
  have h := Red.fill (label := "loop") (body := .name 0) (content := content)
  simp only [Raw.subst, ite_true] at h
  exact .inMeetLeft h

@[simp] theorem lift_lift_subst_one (t s : Raw) : ((t.lift 0).lift 0).subst 1 s = t.lift 0 := by
  rw [← lift_lift t 0 0 (Nat.le_refl 0), lift_subst_self]

theorem red_request_operation {operation operation' : Raw} (rest : Raw)
    (h : Red operation operation') : Red (request operation rest) (request operation' rest) :=
  .inFilled (red_lift (.inMergeLeft (.inFilled (red_lift h 0))) 0)

theorem reds_request_operation {operation operation' : Raw} (rest : Raw)
    (h : Reds operation operation') : Reds (request operation rest) (request operation' rest) :=
  Reds.map (request · rest) (red_request_operation rest) h

theorem red_request_rest (operation : Raw) {rest rest' : Raw} (h : Red rest rest') :
    Red (request operation rest) (request operation rest') :=
  .inFilled (red_lift (.inMergeRight (.inFilled (red_lift h 0))) 0)

theorem reds_request_rest (operation : Raw) {rest rest' : Raw} (h : Reds rest rest') :
    Reds (request operation rest) (request operation rest') :=
  Reds.map (request operation) (red_request_rest operation) h

theorem reds_resume (loop : Raw) {record : Raw} {rest : Raw}
    (h : Reds (restOf record) rest) :
    Reds (.opened "reply" (.meet loop (answer (restOf record) (.name 0))))
      (.opened "reply" (.meet loop (answer rest (.name 0)))) :=
  Reds.map (fun x ↦ .opened "reply" (.meet loop (answer x (.name 0))))
    (fun r ↦ .inOpened (.inMeetRight (.inMeetLeft r))) h

theorem lift_zero_lift_zero (t : Raw) : (t.lift 0).lift 0 = (t.lift 0).lift 1 :=
  (lift_lift t 0 0 (Nat.le_refl 0)).symm

@[simp] theorem sequenceArms_subst_two (next s : Raw) :
    (sequenceArms ((next.lift 0).lift 0)).subst 2 s = sequenceArms (next.lift 0) := by
  rw [lift_zero_lift_zero, ← sequenceArms_lift, lift_subst_self]

@[simp] theorem handleArms_subst_two (handler s : Raw) :
    (handleArms ((handler.lift 0).lift 0)).subst 2 s = handleArms (handler.lift 0) := by
  rw [lift_zero_lift_zero, ← handleArms_lift, lift_subst_self]

@[simp] theorem handleFirstArms_subst_three (handler s : Raw) :
    (handleFirstArms (((handler.lift 0).lift 0).lift 0)).subst 3 s =
      handleFirstArms ((handler.lift 0).lift 0) := by
  have e : ((handler.lift 0).lift 0).lift 2 = ((handler.lift 0).lift 0).lift 0 := by simp
  rw [← e, ← handleFirstArms_lift, lift_subst_self]

theorem unrolled_sequenceArms (next : Raw) :
    Raw.unrolled "loop" (sequenceArms next) =
      runMap (answer (next.lift 0) (.name 0))
        (request (operationOf (.name 0))
          (resumeIn (((Raw.held "loop" (sequenceArms next)).lift 0).lift 0))) := by
  rw [Raw.unrolled]
  generalize Raw.held "loop" (sequenceArms next) = held
  simp [sequenceArms, Raw.subst, resumeIn]

theorem unrolled_handleArms (handler : Raw) :
    Raw.unrolled "loop" (handleArms handler) =
      runMap (.meet (handler.lift 0) (done (.name 0)))
        (.meet (handler.lift 0) (request (operationOf (.name 0))
          (resumeIn (((Raw.held "loop" (handleArms handler)).lift 0).lift 0)))) := by
  rw [Raw.unrolled]
  generalize Raw.held "loop" (handleArms handler) = held
  simp [handleArms, Raw.subst, resumeIn]

theorem unrolled_handleFirstArms (handler : Raw) :
    Raw.unrolled "loop" (handleFirstArms handler) =
      runMap (.meet (handler.lift 0) (done (.name 0)))
        (.meet
          (.merge
            (.opened "Here"
              (.meet ((handler.lift 0).lift 0)
                (request (.name 0)
                  ((resumeIn
                    (((Raw.held "loop" (handleFirstArms handler)).lift 0).lift 0)).lift 0))))
            (.opened "There"
              (request (.name 0)
                ((resumeIn (((Raw.held "loop" (handleFirstArms handler)).lift 0).lift 0)).lift 0))))
          (operationOf (.name 0))) := by
  rw [Raw.unrolled]
  generalize Raw.held "loop" (handleFirstArms handler) = held
  simp [handleFirstArms, Raw.subst, resumeIn, Raw.lift]

theorem sequence_finished_loop (value next : Raw) :
    Reds (sequenceLoopOn (done value) next) (answer next value) := by
  refine .step (loop_unrolls _ _) ?_
  rw [unrolled_sequenceArms]
  refine (runMap_done _ _ value).trans ?_
  simp
  exact .refl _

theorem sequence_request_loop (operation rest next : Raw) :
    Reds (sequenceLoopOn (request operation rest) next)
      (request operation (.opened "reply"
        (sequenceLoopOn (answer (rest.lift 0) (.name 0)) (next.lift 0)))) := by
  refine .step (loop_unrolls _ _) ?_
  rw [unrolled_sequenceArms]
  refine (runMap_request _ _ operation rest).trans ?_
  simp [resumeIn, Raw.subst, held_lift, held_subst]
  refine (reds_request_operation _ (operationOf_requestOf operation rest)).trans ?_
  exact reds_request_rest operation (reds_resume _ (restOf_requestOf _ _))

theorem handle_finished_loop (value handler : Raw) :
    Reds (handleLoopOn (done value) handler) (.meet handler (done value)) := by
  refine .step (loop_unrolls _ _) ?_
  rw [unrolled_handleArms]
  refine (runMap_done _ _ value).trans ?_
  simp [Raw.subst]
  exact .refl _

theorem handle_request_loop (operation rest handler : Raw) :
    Reds (handleLoopOn (request operation rest) handler)
      (.meet handler (request operation (.opened "reply"
        (handleLoopOn (answer (rest.lift 0) (.name 0)) (handler.lift 0))))) := by
  refine .step (loop_unrolls _ _) ?_
  rw [unrolled_handleArms]
  refine (runMap_request _ _ operation rest).trans ?_
  simp [resumeIn, Raw.subst, held_lift, held_subst]
  refine Reds.map (Raw.meet handler) .inMeetRight ?_
  refine (reds_request_operation _ (operationOf_requestOf operation rest)).trans ?_
  exact reds_request_rest operation (reds_resume _ (restOf_requestOf _ _))

theorem handleFirst_finished_loop (value handler : Raw) :
    Reds (handleFirstLoopOn (done value) handler) (.meet handler (done value)) := by
  refine .step (loop_unrolls _ _) ?_
  rw [unrolled_handleFirstArms]
  refine (runMap_done _ _ value).trans ?_
  simp [Raw.subst]
  exact .refl _

theorem handleFirst_request_here_loop (operation rest handler : Raw) :
    Reds (handleFirstLoopOn (request (holding "Here" operation) rest) handler)
      (.meet handler (request operation (.opened "reply"
        (handleFirstLoopOn (answer (rest.lift 0) (.name 0)) (handler.lift 0))))) := by
  refine .step (loop_unrolls _ _) ?_
  rw [unrolled_handleFirstArms]
  refine (runMap_request _ _ _ rest).trans ?_
  simp [resumeIn, Raw.subst, Raw.lift, held_lift, held_subst]
  refine (Reds.map (Raw.meet _) .inMeetRight (operationOf_requestOf _ rest)).trans ?_
  refine .step .distributeLeft (.step (.inMergeLeft (red_holding _ _ _)) ?_)
  refine .step (.inMergeRight (red_holding_miss _ _ (by decide))) (.step .unitRight ?_)
  simp [Raw.subst, held_subst]
  exact Reds.map (Raw.meet handler) .inMeetRight
    (reds_request_rest operation (reds_resume _ (restOf_requestOf _ _)))

theorem handleFirst_request_there_loop (operation rest handler : Raw) :
    Reds (handleFirstLoopOn (request (holding "There" operation) rest) handler)
      (request operation (.opened "reply"
        (handleFirstLoopOn (answer (rest.lift 0) (.name 0)) (handler.lift 0)))) := by
  refine .step (loop_unrolls _ _) ?_
  rw [unrolled_handleFirstArms]
  refine (runMap_request _ _ _ rest).trans ?_
  simp [resumeIn, Raw.subst, Raw.lift, held_lift, held_subst]
  refine (Reds.map (Raw.meet _) .inMeetRight (operationOf_requestOf _ rest)).trans ?_
  refine .step .distributeLeft (.step (.inMergeLeft (red_holding_miss _ _ (by decide))) ?_)
  refine .step (.inMergeRight (red_holding _ _ _)) (.step .unitLeft ?_)
  simp [Raw.subst, held_subst]
  exact reds_request_rest operation (reds_resume _ (restOf_requestOf _ _))

theorem sequence_finished (value next : Raw) :
    Reds (sequenceOn (done value) next) (answer next value) :=
  (sequenceOn_reds _ _).trans (sequence_finished_loop value next)

theorem sequence_request (operation rest next : Raw) :
    Reds (sequenceOn (request operation rest) next)
      (request operation (.opened "reply"
        (sequenceLoopOn (answer (rest.lift 0) (.name 0)) (next.lift 0)))) :=
  (sequenceOn_reds _ _).trans (sequence_request_loop operation rest next)

theorem handle_finished (value handler : Raw) :
    Reds (handleOn (done value) handler) (.meet handler (done value)) :=
  (handleOn_reds _ _).trans (handle_finished_loop value handler)

theorem handle_request (operation rest handler : Raw) :
    Reds (handleOn (request operation rest) handler)
      (.meet handler (request operation (.opened "reply"
        (handleLoopOn (answer (rest.lift 0) (.name 0)) (handler.lift 0))))) :=
  (handleOn_reds _ _).trans (handle_request_loop operation rest handler)

theorem handleFirst_finished (value handler : Raw) :
    Reds (handleFirstOn (done value) handler) (.meet handler (done value)) :=
  (handleFirstOn_reds _ _).trans (handleFirst_finished_loop value handler)

theorem handleFirst_request_here (operation rest handler : Raw) :
    Reds (handleFirstOn (request (holding "Here" operation) rest) handler)
      (.meet handler (request operation (.opened "reply"
        (handleFirstLoopOn (answer (rest.lift 0) (.name 0)) (handler.lift 0))))) :=
  (handleFirstOn_reds _ _).trans (handleFirst_request_here_loop operation rest handler)

theorem handleFirst_request_there (operation rest handler : Raw) :
    Reds (handleFirstOn (request (holding "There" operation) rest) handler)
      (request operation (.opened "reply"
        (handleFirstLoopOn (answer (rest.lift 0) (.name 0)) (handler.lift 0)))) :=
  (handleFirstOn_reds _ _).trans (handleFirst_request_there_loop operation rest handler)

theorem red_perform (operation : Raw) :
    Red (.meet perform (holding "asked" operation)) (request operation finish) := by
  have h := red_holding "asked" (request (.name 0) finish) operation
  simp [Raw.subst] at h
  exact h

def out : Raw := .opened "Done" (.name 0)

theorem handle_out_finished (value : Raw) : Reds (handleOn (done value) out) value := by
  refine (handle_finished value out).trans (.single ?_)
  have h := red_holding "Done" (.name 0) value
  simp [Raw.subst] at h
  exact h

theorem finish_handle_out (value : Raw) :
    Reds (answer finish (handleOn (done value) out)) (done value) := by
  refine (Reds.map (answer finish) (fun r ↦ .inMeetRight (.inFilled (red_lift r 0)))
    (handle_out_finished value)).trans (.single ?_)
  have h := red_holding "reply" (done (.name 0)) value
  simp [Raw.subst] at h
  exact h

theorem handle_out_request (operation rest : Raw) :
    Reds (handleOn (request operation rest) out) .empty :=
  (handle_request operation rest out).trans (.single (red_holding_miss _ _ (by decide)))

inductive IsRun : Raw → Prop where
  | finished (value : Raw) : IsRun (done value)
  | asks (operation : Raw) {body : Raw} : IsRun body →
      IsRun (request operation (.opened "reply" body))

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
  | filled label u ih => intro c; simp [Raw.lift, Raw.subst, ih (c + 1)]
  | opened label b ih => intro c; simp [Raw.lift, Raw.subst, ih (c + 1)]
  | merge u v ihu ihv => intro c; simp [Raw.lift, Raw.subst, ihu, ihv]
  | meet u v ihu ihv => intro c; simp [Raw.lift, Raw.subst, ihu, ihv]
  | empty => intro c; simp [Raw.lift, Raw.subst]

theorem resume (body : Raw) :
    Red (answer ((Raw.opened "reply" body).lift 0) (.name 0)) body := by
  have h := red_holding "reply" (body.lift 1) (.name 0)
  rwa [lift_subst_name body 0] at h

theorem sequence_resume_loop (operation body next : Raw) :
    Reds (sequenceLoopOn (request operation (.opened "reply" body)) next)
      (request operation (.opened "reply" (sequenceLoopOn body (next.lift 0)))) :=
  (sequence_request_loop operation _ next).trans
    (reds_request_rest operation (.single (.inOpened (.inMeetRight (resume body)))))

theorem sequence_finish_loop {run : Raw} (h : IsRun run) :
    Reds (sequenceLoopOn run finish) run := by
  induction h with
  | finished value =>
      refine (sequence_finished_loop value finish).trans (.single ?_)
      have h := red_holding "reply" (done (.name 0)) value
      simp [Raw.subst] at h
      exact h
  | asks operation _ ih =>
      refine (sequence_resume_loop operation _ finish).trans ?_
      simp only [finish_lift]
      exact reds_request_rest operation (Reds.map (Raw.opened _) .inOpened ih)

theorem sequence_finish {run : Raw} (h : IsRun run) : Reds (sequenceOn run finish) run :=
  (sequenceOn_reds _ _).trans (sequence_finish_loop h)

theorem sequenceOn_run {run run' : Raw} (next : Raw) (h : Reds run run') :
    Reds (sequenceOn run next) (sequenceOn run' next) :=
  Reds.map (sequenceOn · next) (fun r ↦ .inMeetLeft (.inMeetRight (.inFilled (red_lift r 0)))) h

theorem sequenceLoopOn_run {run run' : Raw} (next : Raw) (h : Reds run run') :
    Reds (sequenceLoopOn run next) (sequenceLoopOn run' next) :=
  Reds.map (sequenceLoopOn · next) .inMeetRight h

theorem sequenceLoopOn_next (run : Raw) {next next' : Raw} (h : Reds next next') :
    Reds (sequenceLoopOn run next) (sequenceLoopOn run next') := by
  have e : ∀ n, sequenceLoopOn run n = (sequenceLoopOn (run.lift 0) (.name 0)).subst 0 n := by
    intro n
    simp [Raw.subst]
  rw [e next, e next']
  exact reds_subst _ h 0

theorem sequence_assoc_loop {run : Raw} (h : IsRun run) :
    ∀ first second : Raw, ∃ d, Reds (sequenceLoopOn (sequenceLoopOn run first) second) d ∧
      Reds (sequenceLoopOn run
        (.opened "reply"
          (sequenceLoopOn (answer (first.lift 0) (.name 0)) (second.lift 0)))) d := by
  induction h with
  | finished value =>
      intro first second
      refine ⟨sequenceLoopOn (answer first value) second,
        sequenceLoopOn_run second (sequence_finished_loop value first), ?_⟩
      refine (sequence_finished_loop value _).trans (.single ?_)
      have h := red_holding "reply"
        (sequenceLoopOn (answer (first.lift 0) (.name 0)) (second.lift 0)) value
      simp [Raw.subst] at h
      exact h
  | asks operation _ ih =>
      intro first second
      obtain ⟨d, h1, h2⟩ := ih (first.lift 0) (second.lift 0)
      refine ⟨request operation (.opened "reply" d), ?_, ?_⟩
      · refine (sequenceLoopOn_run second (sequence_resume_loop operation _ first)).trans ?_
        exact (sequence_resume_loop operation _ second).trans
          (reds_request_rest operation (Reds.map (Raw.opened _) .inOpened h1))
      · refine (sequence_resume_loop operation _ _).trans
          (reds_request_rest operation (Reds.map (Raw.opened _) .inOpened ?_))
        simpa [Raw.lift] using h2

theorem sequence_assoc {run : Raw} (h : IsRun run) (first second : Raw) :
    ∃ d, Reds (sequenceOn (sequenceOn run first) second) d ∧
      Reds (sequenceOn run
        (.opened "reply" (sequenceOn (answer (first.lift 0) (.name 0)) (second.lift 0)))) d := by
  obtain ⟨d, h1, h2⟩ := sequence_assoc_loop h first second
  refine ⟨d, ?_, ?_⟩
  · refine (sequenceOn_run second (sequenceOn_reds run first)).trans ?_
    exact (sequenceOn_reds _ _).trans h1
  · refine (sequenceOn_reds _ _).trans ((sequenceLoopOn_next run ?_).trans h2)
    exact Reds.map (Raw.opened _) .inOpened (sequenceOn_reds _ _)

def fail : Raw := holding "Fail" .empty

def test : Raw :=
  .merge (.opened "No" (.meet perform (holding "asked" fail))) (.opened "Yes" (done (.name 0)))

theorem handle_run {run run' : Raw} (handler : Raw) (h : Reds run run') :
    Reds (handleOn run handler) (handleOn run' handler) :=
  Reds.map (handleOn · handler) (fun r ↦ .inMeetLeft (.inMeetRight (.inFilled (red_lift r 0)))) h

theorem test_holds (value : Raw) : Reds (.meet test (holding "Yes" value)) (done value) := by
  refine .step .distributeLeft (.step (.inMergeLeft (red_holding_miss _ _ (by decide))) ?_)
  refine .step (.inMergeRight (red_holding _ _ _)) (.step .unitLeft ?_)
  simp [Raw.subst]
  exact .refl _

theorem test_fails (value : Raw) :
    Reds (.meet test (holding "No" value)) (request fail finish) := by
  refine .step .distributeLeft (.step (.inMergeLeft (red_holding _ _ _)) ?_)
  refine .step (.inMergeRight (red_holding_miss _ _ (by decide))) (.step .unitRight ?_)
  simp [Raw.subst, fail]
  exact .single (red_perform _)

def otherwise (fallback : Raw) : Raw := runMap (.name 0) (fallback.lift 0)

theorem otherwise_test_holds (fallback value : Raw) :
    Reds (handleOn (.meet test (holding "Yes" value)) (otherwise fallback)) value := by
  refine (handle_run _ (test_holds value)).trans ((handle_finished value _).trans ?_)
  refine (runMap_done _ _ value).trans ?_
  simp [Raw.subst]
  exact .refl _

theorem otherwise_test_fails (fallback value : Raw) :
    Reds (handleOn (.meet test (holding "No" value)) (otherwise fallback)) fallback := by
  refine (handle_run _ (test_fails value)).trans ((handle_request fail finish _).trans ?_)
  refine (runMap_request _ _ _ _).trans ?_
  simp
  exact .refl _

end Effects

end Core
