import Reference.Staging

namespace Core

namespace Effects

def done : Raw := .index "Done"

def ask : Raw := .index "Ask"

def requestOf (operation rest : Raw) : Raw :=
  .entry "operation" operation (.entry "rest" rest .empty)

def request (operation rest : Raw) : Raw := .app ask (requestOf operation rest)

def operationOf (q : Raw) : Raw := .app q (.index "operation")

def restOf (q : Raw) : Raw := .app q (.index "rest")

def runMap (whenDone whenAsked : Raw) : Raw :=
  .entry "Ask" whenAsked (.entry "Done" whenDone .empty)

@[simp] theorem done_lift (c : Nat) : done.lift c = done := rfl

@[simp] theorem done_subst (j : Nat) (x : Raw) : done.subst j x = done := rfl

@[simp] theorem ask_lift (c : Nat) : ask.lift c = ask := rfl

@[simp] theorem ask_subst (j : Nat) (x : Raw) : ask.subst j x = ask := rfl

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

@[simp] theorem runMap_lift (whenDone whenAsked : Raw) (c : Nat) :
    (runMap whenDone whenAsked).lift c = runMap (whenDone.lift c) (whenAsked.lift c) := rfl

@[simp] theorem runMap_subst (whenDone whenAsked : Raw) (j : Nat) (x : Raw) :
    (runMap whenDone whenAsked).subst j x = runMap (whenDone.subst j x) (whenAsked.subst j x) :=
  rfl

theorem lookup_head (label : String) (value rest : Raw) :
    (Raw.entry label value rest).lookup label = some value := by
  simp [Raw.lookup]

theorem lookup_second {label other : String} (h : label ≠ other) (value value' rest : Raw) :
    (Raw.entry label value (.entry other value' rest)).lookup other = some value' := by
  simp [Raw.lookup, h]

theorem operationOf_requestOf (operation rest : Raw) :
    Red (operationOf (requestOf operation rest)) operation :=
  .found

theorem restOf_requestOf (operation rest : Raw) : Reds (restOf (requestOf operation rest)) rest :=
  .step (.pass (by decide)) (.single .found)

theorem runMap_done (whenDone whenAsked v : Raw) :
    Reds (.app (runMap whenDone whenAsked) (.app done v)) (.app whenDone v) :=
  choosing "Ask" "Done" _ _ v whenDone (lookup_second (by decide) _ _ _)

theorem runMap_request (whenDone whenAsked operation rest : Raw) :
    Reds (.app (runMap whenDone whenAsked) (request operation rest))
      (.app whenAsked (requestOf operation rest)) :=
  choosing "Ask" "Ask" _ _ _ whenAsked (lookup_head _ _ _)

def finish : Raw := .fn (.app done (.name 0))

def perform : Raw := .fn (request (.name 0) finish)

def sequenceWith (self : Raw) : Raw :=
  .fn (.app
    (runMap (.fn (.fn (.app (.name 0) (.name 1))))
      (.fn (.fn (request (operationOf (.name 1))
        (.fn (.app (.app self (.app (restOf (.name 2)) (.name 0))) (.name 1)))))))
    (.name 0))

def sequence : Raw := .define (sequenceWith (.name 4)) (sequenceWith (.name 4))

def handleWith (self : Raw) : Raw :=
  .fn (.app
    (runMap (.fn (.fn (.app (.name 0) (.app done (.name 1)))))
      (.fn (.fn (.app (.name 0) (request (operationOf (.name 1))
        (.fn (.app (.app self (.app (restOf (.name 2)) (.name 0))) (.name 1))))))))
    (.name 0))

def handle : Raw := .define (handleWith (.name 4)) (handleWith (.name 4))

def resumeWith (self : Raw) : Raw :=
  .fn (.app (.app self (.app (restOf (.name 3)) (.name 0))) (.name 2))

def handleFirstWith (self : Raw) : Raw :=
  .fn (.app
    (runMap (.fn (.fn (.app (.name 0) (.app done (.name 1)))))
      (.fn (.fn (.app
        (.entry "Here" (.fn (.app (.name 1) (request (.name 0) (resumeWith self))))
          (.entry "There" (.fn (request (.name 0) (resumeWith self))) .empty))
        (operationOf (.name 1))))))
    (.name 0))

def handleFirst : Raw := .define (handleFirstWith (.name 5)) (handleFirstWith (.name 5))

def here : Raw := .index "Here"

def there : Raw := .index "There"

@[simp] theorem here_lift (c : Nat) : here.lift c = here := rfl

@[simp] theorem here_subst (j : Nat) (x : Raw) : here.subst j x = here := rfl

@[simp] theorem there_lift (c : Nat) : there.lift c = there := rfl

@[simp] theorem there_subst (j : Nat) (x : Raw) : there.subst j x = there := rfl

@[simp] theorem finish_lift (c : Nat) : finish.lift c = finish := rfl

@[simp] theorem finish_subst (j : Nat) (x : Raw) : finish.subst j x = finish := rfl

theorem sequence_closed : sequence.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [sequence, sequenceWith, runMap, request, requestOf, operationOf, restOf, ask,
      Raw.lift, Raw.subst]

theorem handle_closed : handle.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [handle, handleWith, runMap, request, requestOf, operationOf, restOf, ask, done,
      Raw.lift, Raw.subst]

theorem handleFirst_closed : handleFirst.Closed := by
  constructor <;> intro c <;> (try intro x) <;>
    simp [handleFirst, handleFirstWith, resumeWith, runMap, request, requestOf, operationOf,
      restOf, ask, done, Raw.lift, Raw.subst]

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
    simp [sequenceWith, Raw.subst]
  exact h ▸ .inAppFn .unfold

theorem handle_unfold (x : Raw) : Red (.app handle x) (.app (handleWith handle) x) := by
  have h : (handleWith (.name 4)).subst 0 handle = handleWith handle := by
    simp [handleWith, Raw.subst]
  exact h ▸ .inAppFn .unfold

theorem handleFirst_unfold (x : Raw) :
    Red (.app handleFirst x) (.app (handleFirstWith handleFirst) x) := by
  have h : (handleFirstWith (.name 5)).subst 0 handleFirst = handleFirstWith handleFirst := by
    simp [handleFirstWith, resumeWith, Raw.subst]
  exact h ▸ .inAppFn .unfold

theorem sequence_finished (v next : Raw) :
    Reds (.app (.app sequence (.app done v)) next) (.app next v) := by
  refine .step (.inAppFn (sequence_unfold _)) ?_
  refine .step (.inAppFn .substitute) ?_
  simp [Raw.subst, Raw.lift]
  refine (Reds.map (Raw.app · next) .inAppFn (runMap_done _ _ v)).trans ?_
  refine .step (.inAppFn .substitute) ?_
  refine .step .substitute ?_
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
  .inAppArg (.inEntryValue h)

theorem red_request_rest (operation : Raw) {rest rest' : Raw} (h : Red rest rest') :
    Red (request operation rest) (request operation rest') :=
  .inAppArg (.inEntryRest (.inEntryValue h))

theorem reds_request_rest (operation : Raw) {rest rest' : Raw} (h : Reds rest rest') :
    Reds (request operation rest) (request operation rest') :=
  Reds.map (request operation) (red_request_rest operation) h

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
  | entry label u v ihu ihv => intro c; simp [Raw.lift, Raw.subst, ihu, ihv]
  | app f v ihf ihv => intro c; simp [Raw.lift, Raw.subst, ihf, ihv]
  | define v b ihv ihb => intro c; simp [Raw.lift, Raw.subst, ihv (c + 1), ihb (c + 1)]
  | _ => intro c; simp [Raw.lift, Raw.subst]

theorem resume (b : Raw) : Red (.app ((Raw.fn b).lift 0) (.name 0)) b := by
  have r : Red (.app (.fn (b.lift 1)) (.name 0)) ((b.lift 1).subst 0 (.name 0)) := .substitute
  rwa [lift_subst_name b 0] at r

theorem red_perform (u : Raw) : Red (.app perform u) (request u finish) := by
  have h : (request (.name 0) finish).subst 0 u = request u finish := by simp [Raw.subst]
  exact h ▸ .substitute

theorem sequence_request (u k next : Raw) :
    Reds (.app (.app sequence (request u k)) next)
      (request u (.fn (.app (.app sequence (.app (k.lift 0) (.name 0))) (next.lift 0)))) := by
  refine .step (.inAppFn (sequence_unfold _)) ?_
  refine .step (.inAppFn .substitute) ?_
  simp [Raw.subst]
  refine (Reds.map (Raw.app · next) .inAppFn (runMap_request _ _ u k)).trans ?_
  refine .step (.inAppFn .substitute) ?_
  refine .step .substitute ?_
  simp [Raw.subst, lift_subst_self]
  refine .step (red_request_operation _ (operationOf_requestOf u k)) ?_
  exact reds_request_rest u (Reds.map (fun x ↦ .fn (.app (.app sequence (.app x _)) _))
    (fun r ↦ .inFn (.inAppFn (.inAppArg (.inAppFn r)))) (restOf_requestOf _ _))

theorem handle_finished (v h : Raw) :
    Reds (.app (.app handle (.app done v)) h) (.app h (.app done v)) := by
  refine .step (.inAppFn (handle_unfold _)) ?_
  refine .step (.inAppFn .substitute) ?_
  simp [Raw.subst, Raw.lift]
  refine (Reds.map (Raw.app · h) .inAppFn (runMap_done _ _ v)).trans ?_
  refine .step (.inAppFn .substitute) ?_
  refine .step .substitute ?_
  simp [Raw.subst, lift_subst_self]
  exact .refl _

theorem handle_request (u k h : Raw) :
    Reds (.app (.app handle (request u k)) h)
      (.app h (request u (.fn (.app (.app handle (.app (k.lift 0) (.name 0))) (h.lift 0))))) := by
  refine .step (.inAppFn (handle_unfold _)) ?_
  refine .step (.inAppFn .substitute) ?_
  simp [Raw.subst]
  refine (Reds.map (Raw.app · h) .inAppFn (runMap_request _ _ u k)).trans ?_
  refine .step (.inAppFn .substitute) ?_
  refine .step .substitute ?_
  simp [Raw.subst, lift_subst_self]
  refine .step (.inAppArg (red_request_operation _ (operationOf_requestOf u k))) ?_
  exact Reds.map (Raw.app h) .inAppArg (reds_request_rest u
    (Reds.map (fun x ↦ .fn (.app (.app handle (.app x _)) _))
      (fun r ↦ .inFn (.inAppFn (.inAppArg (.inAppFn r)))) (restOf_requestOf _ _)))

theorem handleFirst_finished (v h : Raw) :
    Reds (.app (.app handleFirst (.app done v)) h) (.app h (.app done v)) := by
  refine .step (.inAppFn (handleFirst_unfold _)) ?_
  refine .step (.inAppFn .substitute) ?_
  simp [Raw.subst, Raw.lift]
  refine (Reds.map (Raw.app · h) .inAppFn (runMap_done _ _ v)).trans ?_
  refine .step (.inAppFn .substitute) ?_
  refine .step .substitute ?_
  simp [Raw.subst, lift_subst_self]
  exact .refl _

theorem handleFirst_request_here (e k h : Raw) :
    Reds (.app (.app handleFirst (request (.app here e) k)) h)
      (.app h (request e
        (.fn (.app (.app handleFirst (.app (k.lift 0) (.name 0))) (h.lift 0))))) := by
  refine .step (.inAppFn (handleFirst_unfold _)) ?_
  refine .step (.inAppFn .substitute) ?_
  simp [Raw.subst, Raw.lift]
  refine (Reds.map (Raw.app · h) .inAppFn (runMap_request _ _ _ k)).trans ?_
  refine .step (.inAppFn .substitute) ?_
  refine .step .substitute ?_
  simp [resumeWith, Raw.subst, Raw.lift, lift_subst_self]
  refine .step (.inAppArg (operationOf_requestOf _ k)) ?_
  refine (choosing "Here" "Here" _ _ e _ (lookup_head _ _ _)).trans ?_
  refine .step .substitute ?_
  simp [Raw.subst, lift_subst_self]
  exact Reds.map (Raw.app h) .inAppArg (reds_request_rest e
    (Reds.map (fun x ↦ .fn (.app (.app handleFirst (.app x _)) _))
      (fun r ↦ .inFn (.inAppFn (.inAppArg (.inAppFn r)))) (restOf_requestOf _ _)))

theorem handleFirst_request_there (f k h : Raw) :
    Reds (.app (.app handleFirst (request (.app there f) k)) h)
      (request f (.fn (.app (.app handleFirst (.app (k.lift 0) (.name 0))) (h.lift 0)))) := by
  refine .step (.inAppFn (handleFirst_unfold _)) ?_
  refine .step (.inAppFn .substitute) ?_
  simp [Raw.subst, Raw.lift]
  refine (Reds.map (Raw.app · h) .inAppFn (runMap_request _ _ _ k)).trans ?_
  refine .step (.inAppFn .substitute) ?_
  refine .step .substitute ?_
  simp [resumeWith, Raw.subst, Raw.lift, lift_subst_self]
  refine .step (.inAppArg (operationOf_requestOf _ k)) ?_
  refine (choosing "Here" "There" _ _ f _ (lookup_second (by decide) _ _ _)).trans ?_
  refine .step .substitute ?_
  simp [Raw.subst]
  exact reds_request_rest f
    (Reds.map (fun x ↦ .fn (.app (.app handleFirst (.app x _)) _))
      (fun r ↦ .inFn (.inAppFn (.inAppArg (.inAppFn r)))) (restOf_requestOf _ _))

def out : Raw := .entry "Done" (.fn (.name 0)) .empty

theorem handle_out_finished (v : Raw) : Reds (.app (.app handle (.app done v)) out) v := by
  refine (handle_finished v out).trans ?_
  refine (choosing "Done" "Done" _ _ v _ (lookup_head _ _ _)).trans ?_
  exact .single .substitute

theorem finish_handle_out (v : Raw) :
    Reds (.app finish (.app (.app handle (.app done v)) out)) (.app done v) :=
  (Reds.map (Raw.app finish) .inAppArg (handle_out_finished v)).trans
    (.step .substitute (by simp [Raw.subst]; exact .refl _))

theorem handle_out_request (u k : Raw) : Reds (.app (.app handle (request u k)) out) .empty := by
  refine (handle_request u k out).trans ?_
  refine .step (.choose rfl) ?_
  refine .step (.inAppFn (.pass (by decide))) ?_
  exact .step (.inAppFn .nothing) (.single .nothing)

inductive IsRun : Raw → Prop where
  | finished {v : Raw} : v.isValue = true → IsRun (.app done v)
  | asks {u b : Raw} : IsRun b → IsRun (request u (.fn b))

theorem IsRun.isValue {c : Raw} (h : IsRun c) : c.isValue = true := by
  cases h <;> simp [Raw.isValue, Raw.headIsIndex, done, request, ask, requestOf, *]

theorem sequence_resume (u b next : Raw) :
    Reds (.app (.app sequence (request u (.fn b))) next)
      (request u (.fn (.app (.app sequence b) (next.lift 0)))) :=
  (sequence_request u (.fn b) next).trans
    (reds_request_rest u (.single (.inFn (.inAppFn (.inAppArg (resume b))))))

theorem sequence_finish {c : Raw} (h : IsRun c) : Reds (.app (.app sequence c) finish) c := by
  induction h with
  | @finished v _ =>
      refine (sequence_finished v finish).trans (.step .substitute ?_)
      simp [Raw.subst]
      exact .refl _
  | @asks u b _ ih =>
      refine (sequence_resume u b finish).trans ?_
      simp only [finish_lift]
      exact reds_request_rest u (Reds.map Raw.fn .inFn ih)

theorem sequence_assoc {c : Raw} (h : IsRun c) :
    ∀ f g : Raw, ∃ d, Reds (.app (.app sequence (.app (.app sequence c) f)) g) d ∧
      Reds (.app (.app sequence c)
        (.fn (.app (.app sequence (.app (f.lift 0) (.name 0))) (g.lift 0)))) d := by
  induction h with
  | @finished v _ =>
      intro f g
      refine ⟨.app (.app sequence (.app f v)) g, ?_, ?_⟩
      · exact Reds.map (fun x ↦ .app (.app sequence x) g) (fun r ↦ .inAppFn (.inAppArg r))
          (sequence_finished v f)
      · refine (sequence_finished v _).trans ?_
        refine .step .substitute ?_
        simp [Raw.subst, lift_subst_self]
        exact .refl _
  | @asks u b _ ih =>
      intro f g
      obtain ⟨d, h1, h2⟩ := ih (f.lift 0) (g.lift 0)
      refine ⟨request u (.fn d), ?_, ?_⟩
      · refine (Reds.map (fun x ↦ .app (.app sequence x) g) (fun r ↦ .inAppFn (.inAppArg r))
          (sequence_resume u b f)).trans ?_
        exact (sequence_resume u _ g).trans (reds_request_rest u (Reds.map Raw.fn .inFn h1))
      · refine (sequence_resume u b _).trans (reds_request_rest u (Reds.map Raw.fn .inFn ?_))
        have e : (Raw.fn (.app (.app sequence (.app (f.lift 0) (.name 0))) (g.lift 0))).lift 0 =
            .fn (.app (.app sequence (.app ((f.lift 0).lift 0) (.name 0)))
              ((g.lift 0).lift 0)) := by
          simp [Raw.lift, lift_lift f 0 0 (Nat.le_refl 0), lift_lift g 0 0 (Nat.le_refl 0)]
        rw [e]
        exact h2

def yes : Raw := .index "Yes"

def no : Raw := .index "No"

def fail : Raw := .index "Fail"

def test : Raw :=
  .entry "No" (.fn (.app perform fail)) (.entry "Yes" (.fn (.app done (.name 0))) .empty)

theorem handle_run {a a' : Raw} (h : Raw) (r : Reds a a') :
    Reds (.app (.app handle a) h) (.app (.app handle a') h) :=
  Reds.map (fun x ↦ .app (.app handle x) h) (fun r ↦ .inAppFn (.inAppArg r)) r

theorem test_holds (u : Raw) : Reds (.app test (.app yes u)) (.app done u) := by
  refine (choosing "No" "Yes" _ _ u _ (lookup_second (by decide) _ _ _)).trans ?_
  refine .step .substitute ?_
  simp [Raw.subst]
  exact .refl _

theorem test_fails (u : Raw) : Reds (.app test (.app no u)) (request fail finish) := by
  refine (choosing "No" "No" _ _ u _ (lookup_head _ _ _)).trans ?_
  refine .step .substitute ?_
  simp only [Raw.subst]
  exact .single (red_perform fail)

def otherwise (b : Raw) : Raw := runMap (.fn (.name 0)) (.fn (b.lift 0))

theorem otherwise_test_holds (b u : Raw) :
    Reds (.app (.app handle (.app test (.app yes u))) (otherwise b)) u := by
  refine (handle_run _ (test_holds u)).trans ((handle_finished u _).trans ?_)
  refine (runMap_done _ _ u).trans ?_
  exact .single .substitute

theorem otherwise_test_fails (b u : Raw) :
    Reds (.app (.app handle (.app test (.app no u))) (otherwise b)) b := by
  refine (handle_run _ (test_fails u)).trans ((handle_request fail finish _).trans ?_)
  refine (runMap_request _ _ _ _).trans ?_
  refine .step .substitute ?_
  simp [lift_subst_self]
  exact .refl _

end Effects

end Core
