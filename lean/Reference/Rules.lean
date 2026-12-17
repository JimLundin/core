import Reference.Reduce
import Reference.Subst

namespace Core

inductive Same : Raw → Raw → Prop where
  | refl (term : Raw) : Same term term
  | symm {a b : Raw} : Same a b → Same b a
  | trans {a b c : Raw} : Same a b → Same b c → Same a c
  | reduce {a b : Raw} : Red a b → Same a b
  | opened (label : String) {a b : Raw} : Same a b → Same (.opened label a) (.opened label b)
  | closed (label : String) {a b : Raw} : Same a b → Same (.closed label a) (.closed label b)
  | sum {a b c d : Raw} : Same a b → Same c d → Same (.sum a c) (.sum b d)
  | product {a b c d : Raw} : Same a b → Same c d → Same (.product a c) (.product b d)
  | meet {a b c d : Raw} : Same a b → Same c d → Same (.meet a c) (.meet b d)
  | sumComm (a b : Raw) : Same (.sum a b) (.sum b a)
  | sumAssoc (a b c : Raw) : Same (.sum a (.sum b c)) (.sum (.sum a b) c)
  | productComm (a b : Raw) : Same (.product a b) (.product b a)
  | productAssoc (a b c : Raw) : Same (.product a (.product b c)) (.product (.product a b) c)
  | meetComm (a b : Raw) : Same (.meet a b) (.meet b a)

theorem bare_open_meets (label : String) (body content : Raw) :
    Red (.meet (.bareOpen label body) (.closed label content)) body := by
  simpa only [Raw.bareOpen, lift_subst_self] using
    (Red.close (label := label) (body := body.lift 0) (content := content))

theorem bare_close_meets (label : String) (body content : Raw) :
    Red (.meet (.opened label body) (.bareClose label content)) (body.subst 0 content) := by
  simpa only [Raw.bareClose, Raw.held, lift_subst_self] using
    (Red.close (label := label) (body := body) (content := content.lift 0))

theorem self_close_meets (label : String) :
    Red (.meet (.opened label (.name 0)) (.closed label (.name 0)))
      (.closed label (.name 0)) := Red.close

def Raw.carried (label : String) (body content : Raw) : Raw :=
  .meet (.opened label body) (.closed label content)

theorem carried_reds (label : String) (body content : Raw) :
    Reds (Raw.carried label body content) (body.subst 0 (Raw.held label content)) :=
  .single .close

theorem held_lift (label : String) (content : Raw) :
    Raw.held label (content.lift 1) = (Raw.held label content).lift 0 := by
  simp [Raw.held, lift_subst_hi content 0 0 _ (Nat.le_refl 0), Raw.lift]

theorem carried_word (label : String) (content : Raw) :
    ∃ c, Reds (Raw.carried label (.name 0) content) c ∧
      Reds (Raw.carried label content (.closed label (content.lift 1))) c := by
  refine ⟨Raw.held label content, ?_, ?_⟩
  · have h := carried_reds label (.name 0) content
    simpa [Raw.subst] using h
  · have h := carried_reds label content (.closed label (content.lift 1))
    have e : Raw.held label (.closed label (content.lift 1)) = .closed label content := by
      have l := lift_subst_self content 1
        ((Raw.closed label (Raw.closed label (content.lift 1))).lift 0)
      simp [Raw.held, Raw.subst, l]
    rw [e] at h
    exact h

theorem carried_other_word (label : String) (n : Nat) (content : Raw) :
    Reds (Raw.carried label (.name (n + 1)) content) (.name n) := by
  have h := carried_reds label (.name (n + 1)) content
  simpa [Raw.subst] using h

theorem carried_zero (label : String) (content : Raw) :
    Reds (Raw.carried label .zero content) .zero :=
  carried_reds label .zero content

theorem carried_one (label : String) (content : Raw) :
    Reds (Raw.carried label .one content) .one :=
  carried_reds label .one content

theorem Reds.sum {left left' right right' : Raw} (hl : Reds left left')
    (hr : Reds right right') : Reds (.sum left right) (.sum left' right') :=
  (Reds.map (Raw.sum · _) Red.inSumLeft hl).trans (Reds.map (Raw.sum _) Red.inSumRight hr)

theorem Reds.product {left left' right right' : Raw} (hl : Reds left left')
    (hr : Reds right right') : Reds (.product left right) (.product left' right') :=
  (Reds.map (Raw.product · _) Red.inProductLeft hl).trans
    (Reds.map (Raw.product _) Red.inProductRight hr)

theorem Reds.meet {left left' right right' : Raw} (hl : Reds left left')
    (hr : Reds right right') : Reds (.meet left right) (.meet left' right') :=
  (Reds.map (Raw.meet · _) Red.inMeetLeft hl).trans (Reds.map (Raw.meet _) Red.inMeetRight hr)

theorem carried_sum (label : String) (first second content : Raw) :
    ∃ c, Reds (Raw.carried label (.sum first second) content) c ∧
      Reds (.sum (Raw.carried label first content) (Raw.carried label second content)) c :=
  ⟨_, carried_reds label (.sum first second) content,
    Reds.sum (carried_reds label first content) (carried_reds label second content)⟩

theorem carried_product (label : String) (first second content : Raw) :
    ∃ c, Reds (Raw.carried label (.product first second) content) c ∧
      Reds (.product (Raw.carried label first content) (Raw.carried label second content)) c :=
  ⟨_, carried_reds label (.product first second) content,
    Reds.product (carried_reds label first content) (carried_reds label second content)⟩

theorem carried_meet (label : String) (left right content : Raw) :
    ∃ c, Reds (Raw.carried label (.meet left right) content) c ∧
      Reds (.meet (Raw.carried label left content) (Raw.carried label right content)) c :=
  ⟨_, carried_reds label (.meet left right) content,
    Reds.meet (carried_reds label left content) (carried_reds label right content)⟩

def Raw.exchanged (body : Raw) : Raw := (body.lift 2).subst 0 (.name 1)

theorem exchanged_subst (body value : Raw) :
    (Raw.exchanged body).subst 1 value = body.subst 0 value := by
  have h := subst_subst (body.lift 2) 0 1 (.name 1) value (Nat.zero_le 1)
  simp only [Raw.exchanged, h, lift_subst_self, Raw.subst, ite_true]

theorem carried_opened (label other : String) (body content : Raw) :
    ∃ c, Reds (Raw.carried label (.opened other (Raw.exchanged body)) content) c ∧
      Reds (.opened other (Raw.carried label body (content.lift 1))) c := by
  refine ⟨.opened other (body.subst 0 ((Raw.held label content).lift 0)), ?_, ?_⟩
  · have h := carried_reds label (.opened other (Raw.exchanged body)) content
    simpa [Raw.subst, exchanged_subst] using h
  · have h := carried_reds label body (content.lift 1)
    rw [held_lift] at h
    exact Reds.map (Raw.opened other) Red.inOpened h

theorem carried_closed (label other : String) (inner content : Raw) :
    ∃ c, Reds (Raw.carried label (.closed other (Raw.exchanged inner)) content) c ∧
      Reds (.closed other (Raw.carried label inner (content.lift 1))) c := by
  refine ⟨.closed other (inner.subst 0 ((Raw.held label content).lift 0)), ?_, ?_⟩
  · have h := carried_reds label (.closed other (Raw.exchanged inner)) content
    simpa [Raw.subst, exchanged_subst] using h
  · have h := carried_reds label inner (content.lift 1)
    rw [held_lift] at h
    exact Reds.map (Raw.closed other) Red.inClosed h

theorem choosing {label other : String} (body body' content : Raw) (h : other ≠ label) :
    Reds (.meet (.product (.opened label body) (.opened other body')) (.closed label content))
      (body.subst 0 (Raw.held label content)) :=
  .step (.meetProductLeft rfl)
    (.step (.inProductLeft .close)
      (.step (.inProductRight (.miss (Ne.symm h))) (.single .productOneRight)))

theorem selecting {label other : String} (body content content' : Raw) (h : other ≠ label) :
    Reds (.meet (.opened label body)
        (.product (.closed label content) (.closed other content')))
      (body.subst 0 (Raw.held label content)) :=
  .step (.meetProductRight rfl)
    (.step (.inProductLeft .close)
      (.step (.inProductRight (.miss h)) (.single .productOneRight)))

theorem sum_before_product {label other : String} (body body' content content' : Raw)
    (h : other ≠ label) :
    Reds (.meet (.sum (.opened label body) (.opened other body'))
        (.product (.closed label content) (.closed other content')))
      (.sum (body.subst 0 (Raw.held label content))
        (body'.subst 0 (Raw.held other content'))) := by
  refine .step .meetSumLeft (Reds.sum ?_ ?_)
  · exact selecting body content content' h
  · refine .step (.meetProductRight rfl) ?_
    refine .step (.inProductLeft (.miss (Ne.symm h))) ?_
    exact .step (.inProductRight .close) (.single .productOneLeft)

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

theorem run_reds (n : Nat) : ∀ t, Reds t (t.run n) := by
  induction n with
  | zero => intro t; exact .refl _
  | succ n ih =>
      intro t
      cases hs : t.step with
      | none => simp only [Raw.run, hs]; exact .refl _
      | some t' => simp only [Raw.run, hs]; exact .step (step_sound t t' hs) (ih t')

theorem Reds.same {a b : Raw} (steps : Reds a b) : Same a b := by
  induction steps with
  | refl => exact .refl _
  | step h _ ih => exact .trans (.reduce h) ih

theorem run_same (n : Nat) (t : Raw) : Same t (t.run n) := (run_reds n t).same

end Core
