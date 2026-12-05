import Model.Core

namespace Core

abbrev RunP {B Ops : Type} (Reply : Ops → Type) : Sum B Ops → Type :=
  typeCases (fun _ => Empty) Reply

abbrev Run (Ops : Type) (Reply : Ops → Type) (B : Type) : Type :=
  W (Sum B Ops) (RunP Reply)

namespace Run

variable {Ops : Type} {Reply : Ops → Type} {A B C : Type}

def done (b : B) : Run Ops Reply B := .mk (.inl b) fromEmpty

def ask (u : Ops) (k : Reply u → Run Ops Reply B) : Run Ops Reply B := .mk (.inr u) k

def perform (u : Ops) : Run Ops Reply (Reply u) := ask u done

def handle (ret : B → C) (on : (u : Ops) → (Reply u → C) → C) : Run Ops Reply B → C :=
  W.fold (fun s => sumElim (C := fun s => (RunP Reply s → C) → C)
    (fun b _ => ret b) (fun u results => on u results) s)

def bind (c : Run Ops Reply A) (rest : A → Run Ops Reply B) : Run Ops Reply B :=
  handle rest ask c

theorem E1 (u : Ops) : perform (Reply := Reply) u = ask u (fun r => done r) := rfl

theorem D_done (a : A) (rest : A → Run Ops Reply B) : bind (done a) rest = rest a := rfl

theorem E2 (u : Ops) (k : Reply u → Run Ops Reply A) (rest : A → Run Ops Reply B) :
    bind (ask u k) rest = ask u (fun w => bind (k w) rest) := rfl

theorem H1 (ret : B → C) (on : (u : Ops) → (Reply u → C) → C) (b : B) :
    handle ret on (done b) = ret b := rfl

theorem H2 (ret : B → C) (on : (u : Ops) → (Reply u → C) → C)
    (u : Ops) (k : Reply u → Run Ops Reply B) :
    handle ret on (ask u k) = on u (fun w => handle ret on (k w)) := rfl

theorem bind_done : (c : Run Ops Reply B) → bind c done = c
  | .mk (.inl b) parts => by
      have h : parts = fromEmpty := funext fun e => (e : Empty).elim
      subst h
      rfl
  | .mk (.inr u) k => by
      have ih : (fun w => bind (k w) done) = k := funext fun w => bind_done (k w)
      exact congrArg (ask u) ih

theorem bind_assoc (f : A → Run Ops Reply B) (g : B → Run Ops Reply C) :
    (c : Run Ops Reply A) → bind (bind c f) g = bind c (fun a => bind (f a) g)
  | .mk (.inl _) parts => by
      have h : parts = fromEmpty := funext fun e => (e : Empty).elim
      subst h
      rfl
  | .mk (.inr u) k => by
      have ih : (fun w => bind (bind (k w) f) g) = fun w => bind (k w) (fun a => bind (f a) g) :=
        funext fun w => bind_assoc f g (k w)
      exact congrArg (ask u) ih

def out {R0 : Empty → Type} : Run Empty R0 B → B := handle id (fun u _ => nomatch u)

theorem E4_out_done {R0 : Empty → Type} (b : B) : out (R0 := R0) (done b) = b := rfl

theorem E4_done_out {R0 : Empty → Type} : (c : Run Empty R0 B) → done (out c) = c
  | .mk (.inl _) parts => by
      have h : parts = fromEmpty := funext fun e => (e : Empty).elim
      subst h
      rfl
  | .mk (.inr u) _ => nomatch u

def handleIn {Ops1 Ops2 : Type} {R1 : Ops1 → Type} {R2 : Ops2 → Type}
    (ret : B → Run Ops2 R2 C)
    (on : (u : Ops1) → (R1 u → Run Ops2 R2 C) → Run Ops2 R2 C) :
    Run (Sum Ops1 Ops2) (typeCases R1 R2) B → Run Ops2 R2 C :=
  handle ret (sumElim (C := fun u => (typeCases R1 R2 u → Run Ops2 R2 C) → Run Ops2 R2 C)
    on (fun u results => ask u results))

theorem H2_in {Ops1 Ops2 : Type} {R1 : Ops1 → Type} {R2 : Ops2 → Type}
    (ret : B → Run Ops2 R2 C) (on : (u : Ops1) → (R1 u → Run Ops2 R2 C) → Run Ops2 R2 C)
    (u : Ops1) (k : R1 u → Run (Sum Ops1 Ops2) (typeCases R1 R2) B) :
    handleIn ret on (ask (.inl u) k) = on u (fun w => handleIn ret on (k w)) := rfl

theorem H3 {Ops1 Ops2 : Type} {R1 : Ops1 → Type} {R2 : Ops2 → Type}
    (ret : B → Run Ops2 R2 C) (on : (u : Ops1) → (R1 u → Run Ops2 R2 C) → Run Ops2 R2 C)
    (u : Ops2) (k : R2 u → Run (Sum Ops1 Ops2) (typeCases R1 R2) B) :
    handleIn ret on (ask (.inr u) k) = ask u (fun w => handleIn ret on (k w)) := rfl

abbrev Failing (B : Type) : Type := Run Unit (fun _ => Empty) B

def fail : Failing B := ask () fromEmpty

def orElse (a b : Failing B) : Failing B := handle done (fun _ _ => b) a

theorem orElse_fail : (a : Failing B) → orElse a fail = a
  | .mk (.inl _) parts => by
      have h : parts = fromEmpty := funext fun e => (e : Empty).elim
      subst h
      rfl
  | .mk (.inr ()) k => by
      have h : k = fromEmpty := funext fun e => (e : Empty).elim
      subst h
      rfl

theorem F1_holds (x : B) (b : Failing B) : orElse (done x) b = done x := rfl

theorem F1_fails (k : Empty → Failing B) (b : Failing B) : orElse (ask () k) b = b := rfl

end Run

section terms

variable {Γ : Scope} (B Ops : Fam Γ) (Reply : Fam (Γ.val Ops)) (C : Fam Γ)

abbrev RunS : Fam Γ := fun ρ => Sum (B ρ) (Ops ρ)

abbrev RunPos : Fam (Γ.val (RunS B Ops)) := fun e => RunP (fun u => Reply ⟨e.1, u⟩) e.2

abbrev RunFam : Fam Γ := fun ρ => Run (Ops ρ) (fun u => Reply ⟨ρ, u⟩) (B ρ)

def runTy (bT : TyTm Γ B) (opsT : TyTm Γ Ops) (replyT : TyTm (Γ.val Ops) Reply) :
    TyTm Γ (RunFam B Ops Reply) :=
  .w (.sum bT opsT) (.cases (.underVal .empty) replyT)

def doneT {b : (ρ : Γ) → B ρ} (bt : Tm Γ B b) :
    Tm Γ (RunFam B Ops Reply) (fun ρ => Run.done (b ρ)) :=
  Tm.sup (S := RunS B Ops) (P := RunPos B Ops Reply)
    (Tm.app (A := B) (B := fun e => Sum (B e.1) (Ops e.1)) .left bt) .fnEmpty

def askT {u : (ρ : Γ) → Ops ρ} {k : (ρ : Γ) → Reply ⟨ρ, u ρ⟩ → RunFam B Ops Reply ρ}
    (ut : Tm Γ Ops u) (kt : Tm Γ (fun ρ => Reply ⟨ρ, u ρ⟩ → RunFam B Ops Reply ρ) k) :
    Tm Γ (RunFam B Ops Reply) (fun ρ => Run.ask (u ρ) (k ρ)) :=
  Tm.sup (S := RunS B Ops) (P := RunPos B Ops Reply)
    (Tm.app (A := Ops) (B := fun e => Sum (B e.1) (Ops e.1)) .right ut) kt

abbrev HS0 : Scope := (Γ.val (RunS B Ops)).val (fun e => RunPos B Ops Reply e → C e.1)

abbrev HS1a : Scope := (HS0 B Ops Reply C).val (fun q => B q.1.1)

abbrev HS1b : Scope := (HS0 B Ops Reply C).val (fun q => Ops q.1.1)

abbrev HS2a : Scope :=
  (HS1a B Ops Reply C).val (fun e => RunPos B Ops Reply ⟨e.1.1.1, .inl e.2⟩ → C e.1.1.1)

abbrev HS2b : Scope :=
  (HS1b B Ops Reply C).val (fun e => RunPos B Ops Reply ⟨e.1.1.1, .inr e.2⟩ → C e.1.1.1)

def handleT {ret : (ρ : Γ) → B ρ → C ρ}
    {on : (ρ : Γ) → (u : Ops ρ) → (Reply ⟨ρ, u⟩ → C ρ) → C ρ}
    (retT : Tm Γ (fun ρ => B ρ → C ρ) ret)
    (onT : Tm Γ (fun ρ => (u : Ops ρ) → (Reply ⟨ρ, u⟩ → C ρ) → C ρ) on) :
    Tm Γ (fun ρ => RunFam B Ops Reply ρ → C ρ) (fun ρ => Run.handle (ret ρ) (on ρ)) :=
  Tm.fold (S := RunS B Ops) (P := RunPos B Ops Reply) (C := C)
    (Tm.app (A := fun (q : HS0 B Ops Reply C) => RunPos B Ops Reply q.1 → C q.1.1)
        (B := fun e => C e.1.1.1)
      (Tm.app (A := fun (q : HS0 B Ops Reply C) => RunS B Ops q.1.1)
          (B := fun e => (RunPos B Ops Reply ⟨e.1.1.1, e.2⟩ → C e.1.1.1) → C e.1.1.1)
        (Tm.fnSum (A := fun (q : HS0 B Ops Reply C) => B q.1.1) (B := fun q => Ops q.1.1)
            (C := fun e => (RunPos B Ops Reply ⟨e.1.1.1, e.2⟩ → C e.1.1.1) → C e.1.1.1)
          (Tm.fn (A := fun (e : HS1a B Ops Reply C) =>
                RunPos B Ops Reply ⟨e.1.1.1, .inl e.2⟩ → C e.1.1.1)
              (B := fun e => C e.1.1.1.1)
            (Tm.app (A := fun (e : HS2a B Ops Reply C) => B e.1.1.1.1)
                (B := fun e => C e.1.1.1.1.1)
              (.underVal (.underVal (.underVal (.underVal retT)))) (.underVal .here)))
          (Tm.fn (A := fun (e : HS1b B Ops Reply C) =>
                RunPos B Ops Reply ⟨e.1.1.1, .inr e.2⟩ → C e.1.1.1)
              (B := fun e => C e.1.1.1.1)
            (Tm.app (A := fun (e : HS2b B Ops Reply C) =>
                  Reply ⟨e.1.1.1.1, e.1.2⟩ → C e.1.1.1.1)
                (B := fun e => C e.1.1.1.1.1)
              (Tm.app (A := fun (e : HS2b B Ops Reply C) => Ops e.1.1.1.1)
                  (B := fun e => (Reply ⟨e.1.1.1.1.1, e.2⟩ → C e.1.1.1.1.1) → C e.1.1.1.1.1)
                (.underVal (.underVal (.underVal (.underVal onT)))) (.underVal .here))
              .here)))
        (.underVal .here))
      .here)

end terms

end Core
