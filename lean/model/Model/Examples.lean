import Model.Core
import Model.Effects

namespace Core

variable {Γ : Scope} {A : Fam Γ}

def parity : TyTm Γ (fun _ => Sum Unit Unit) := .sum .unit .unit

def even : Tm Γ (fun _ => Sum Unit Unit) (fun _ => .inl ()) :=
  Tm.app (A := fun _ => Unit) (B := fun _ => Sum Unit Unit) .left .unit

def odd : Tm Γ (fun _ => Sum Unit Unit) (fun _ => .inr ()) :=
  Tm.app (A := fun _ => Unit) (B := fun _ => Sum Unit Unit) .right .unit

def pick : TyTm (Γ.val (fun _ => Sum Unit Unit))
    (fun e => typeCases (fun _ => Int) (fun _ => (_ : Int) × Int) e.2) :=
  .cases (A := fun _ => Unit) (B := fun _ => Unit) (.underVal .int) (.underVal (.prod .int (.underVal .int)))

example : (TyTm.at (pick (Γ := Γ)) even).den = fun _ => Int := rfl

example : (TyTm.at (pick (Γ := Γ)) odd).den = fun _ => (_ : Int) × Int := rfl

def tagged : TyTm Γ (fun _ => (p : Sum Unit Unit) × typeCases (fun _ => Int) (fun _ => (_ : Int) × Int) p) :=
  .prod parity pick

def taggedEven : Tm Γ (tagged (Γ := Γ)).den (fun _ => ⟨.inl (), (3 : Int)⟩) :=
  Tm.pair (B := (pick (Γ := Γ)).den) even (.lit 3)

def taggedOdd : Tm Γ (tagged (Γ := Γ)).den (fun _ => ⟨.inr (), ⟨(1 : Int), (2 : Int)⟩⟩) :=
  Tm.pair (B := (pick (Γ := Γ)).den) odd (Tm.pair (B := fun _ => Int) (.lit 1) (.lit 2))

def same : Tm Γ.ty (fun (p : Γ.ty) => p.2 → p.2) (fun _ x => x) :=
  Tm.fn (A := fun (p : Γ.ty) => p.2) (B := fun e => e.1.2) .here

example : (Tm.app (B := fun _ => Int) (Tm.fill (same (Γ := Γ)) .int) (.lit 7)).den = fun _ => (7 : Int) := rfl

abbrev Use1 (Γ : Scope) : Scope := Γ.ty.val (fun p => p.2 → p.2)
abbrev Use2 (Γ : Scope) : Scope := (Use1 Γ).val (fun e => e.1.2)

def use : Tm Γ.ty (fun (p : Γ.ty) => (p.2 → p.2) → p.2 → p.2) (fun _ f x => f x) :=
  Tm.fn (A := fun (p : Γ.ty) => p.2 → p.2) (B := fun e => e.1.2 → e.1.2)
    (Tm.fn (A := fun (e : Use1 Γ) => e.1.2) (B := fun e => e.1.1.2)
      (Tm.app (A := fun (e : Use2 Γ) => e.1.1.2) (B := fun e => e.1.1.1.2)
        (.underVal .here) .here))

def double : Tm Γ (fun _ => Int → Int) (fun _ n => n + n) :=
  Tm.fn (A := fun _ => Int) (B := fun _ => Int)
    (Tm.app (A := fun _ => (_ : Int) × Int) (B := fun _ => Int) .add
      (Tm.pair (A := fun _ => Int) (B := fun _ => Int) .here .here))

example : (Tm.app (A := fun _ => Int) (B := fun _ => Int)
    (Tm.app (A := fun _ => Int → Int) (B := fun _ => Int → Int) (Tm.fill (use (Γ := Γ)) .int) double)
    (.lit 4)).den = fun _ => (8 : Int) := rfl

abbrev ListS : Type := Sum Unit Int
abbrev ListP : ListS → Type := typeCases (fun _ => Empty) (fun _ => Unit)
abbrev ListInt : Type := W ListS ListP

def listTy : TyTm Γ (fun _ => ListInt) :=
  .w (.sum .unit .int)
    (.cases (A := fun _ => Unit) (B := fun _ => Int) (.underVal .empty) (.underVal .unit))

def nilT : Tm Γ (fun _ => ListInt) (fun _ => .mk (.inl ()) fromEmpty) :=
  Tm.sup (S := fun _ => ListS) (P := fun e => ListP e.2)
    (Tm.app (A := fun _ => Unit) (B := fun _ => ListS) .left .unit) .fnEmpty

def consT {h : Γ → Int} {t : Γ → ListInt}
    (head : Tm Γ (fun _ => Int) h) (tail : Tm Γ (fun _ => ListInt) t) :
    Tm Γ (fun _ => ListInt) (fun ρ => .mk (.inr (h ρ)) (fun _ => t ρ)) :=
  Tm.sup (S := fun _ => ListS) (P := fun e => ListP e.2)
    (Tm.app (A := fun _ => Int) (B := fun _ => ListS) .right head)
    (Tm.fn (A := fun _ => Unit) (B := fun _ => ListInt) (.underVal tail))

abbrev SumScope (Γ : Scope) : Scope := (Γ.val (fun _ => ListS)).val (fun e => ListP e.2 → Int)

abbrev sumStep (q : SumScope Γ) : Int :=
  sumElim (C := fun s => (ListP s → Int) → Int) (fun _ _ => 0) (fun h g => h + g ()) q.1.2 q.2

def sumStepT : Tm (SumScope Γ) (fun _ => Int) sumStep :=
  Tm.app (A := fun (q : SumScope Γ) => ListP q.1.2 → Int) (B := fun _ => Int)
    (Tm.app (A := fun _ => ListS) (B := fun e => (ListP e.2 → Int) → Int)
      (Tm.fnSum (A := fun _ => Unit) (B := fun _ => Int) (C := fun e => (ListP e.2 → Int) → Int)
        (Tm.fn (A := fun e => ListP (.inl e.2) → Int) (B := fun _ => Int) (.lit 0))
        (Tm.fn (A := fun e => ListP (.inr e.2) → Int) (B := fun _ => Int)
          (Tm.app (A := fun _ => (_ : Int) × Int) (B := fun _ => Int) .add
            (Tm.pair (A := fun _ => Int) (B := fun _ => Int) (.underVal .here)
              (Tm.app (A := fun _ => Unit) (B := fun _ => Int) .here .unit)))))
      (.underVal .here))
    .here

def sumT : Tm Γ (fun _ => ListInt → Int)
    (fun ρ => W.fold (fun s results => sumStep (Γ := Γ) ⟨⟨ρ, s⟩, results⟩)) :=
  Tm.fold (S := fun _ => ListS) (P := fun e => ListP e.2) (C := fun _ => Int) sumStepT

example : (Tm.app (A := fun _ => ListInt) (B := fun _ => Int) (sumT (Γ := Γ))
    (consT (.lit 1) (consT (.lit 2) (consT (.lit 3) nilT)))).den = fun _ => (6 : Int) := rfl

abbrev NatS : Type := Sum Unit Unit
abbrev NatP : NatS → Type := typeCases (fun _ => Empty) (fun _ => Unit)
abbrev NatW : Type := W NatS NatP

def zeroN : Tm Γ (fun _ => NatW) (fun _ => .mk (.inl ()) fromEmpty) :=
  Tm.sup (S := fun _ => NatS) (P := fun e => NatP e.2)
    (Tm.app (A := fun _ => Unit) (B := fun _ => NatS) .left .unit) .fnEmpty

def succN {n : Γ → NatW} (nt : Tm Γ (fun _ => NatW) n) :
    Tm Γ (fun _ => NatW) (fun ρ => .mk (.inr ()) (fun _ => n ρ)) :=
  Tm.sup (S := fun _ => NatS) (P := fun e => NatP e.2)
    (Tm.app (A := fun _ => Unit) (B := fun _ => NatS) .right .unit)
    (Tm.fn (A := fun _ => Unit) (B := fun _ => NatW) (.underVal nt))

abbrev tupleStepFam (q : (Γ.val (fun _ => NatS)).big (fun e => NatP e.2 → Type)) : Type :=
  sumElim (C := fun s => (NatP s → Type) → Type)
    (fun _ _ => Unit) (fun _ k => (_ : Int) × k ()) q.1.2 q.2

def tupleStep : TyTm ((Γ.val (fun _ => NatS)).big (fun e => NatP e.2 → Type)) tupleStepFam :=
  TyTm.casesUnder (A := fun _ => Unit) (B := fun _ => Unit) (K := fun e => NatP e.2 → Type)
    .unit
    (TyTm.prod (A := fun _ => Int) (B := fun e => e.1.2 ()) .int
      (.underVal (TyTm.part (Q := fun e => NatP (.inr e.2)) .unit)))

def tuple : TyTm (Γ.val (fun _ => NatW))
    (fun e => W.fold (fun s parts => tupleStepFam (Γ := Γ) ⟨⟨e.1, s⟩, parts⟩) e.2) :=
  TyTm.fold (S := fun _ => NatS) (P := fun e => NatP e.2) tupleStep

example : (TyTm.at (tuple (Γ := Γ)) zeroN).den = fun _ => Unit := rfl

example : (TyTm.at (tuple (Γ := Γ)) (succN (succN zeroN))).den
    = fun _ => (_ : Int) × (_ : Int) × Unit := rfl

def pairOfTwo : Tm Γ (TyTm.at (tuple (Γ := Γ)) (succN (succN zeroN))).den
    (fun _ => ⟨(1 : Int), ⟨(2 : Int), ()⟩⟩) :=
  Tm.pair (A := fun _ => Int) (B := fun _ => (_ : Int) × Unit) (.lit 1)
    (Tm.pair (A := fun _ => Int) (B := fun _ => Unit) (.lit 2) .unit)

example : (TyTm.at (tuple (Γ := Γ)) (succN (succN (succN zeroN)))).den
    = fun _ => (_ : Int) × (_ : Int) × (_ : Int) × Unit := rfl

def tripleOfInts : Tm Γ (TyTm.at (tuple (Γ := Γ)) (succN (succN (succN zeroN)))).den
    (fun _ => ⟨(1 : Int), ⟨(2 : Int), ⟨(3 : Int), ()⟩⟩⟩) :=
  Tm.pair (A := fun _ => Int) (B := fun _ => (_ : Int) × (_ : Int) × Unit) (.lit 1)
    (Tm.pair (A := fun _ => Int) (B := fun _ => (_ : Int) × Unit) (.lit 2)
      (Tm.pair (A := fun _ => Int) (B := fun _ => Unit) (.lit 3) .unit))

def oneTwoThree : Tm Γ (fun _ => ListInt)
    (fun _ => .mk (.inr 1) fun _ => .mk (.inr 2) fun _ => .mk (.inr 3) fun _ => .mk (.inl ()) fromEmpty) :=
  consT (.lit 1) (consT (.lit 2) (consT (.lit 3) nilT))

def twice (x : Int) : Run Int (fun _ => Int) Int :=
  Run.bind (Run.perform x) (fun y => Run.perform y)

def fives : Run Int (fun _ => Int) Int → Int :=
  Run.handle id (fun _ k => k 5)

def both : Run Int (fun _ => Int) Int → List Int :=
  Run.handle (fun v => [v]) (fun _ k => k 0 ++ k 1)

example : fives (twice 1) = 5 := rfl

example : both (twice 1) = [0, 1, 0, 1] := rfl

example : Run.orElse (Run.fail : Run.Failing Int) (Run.done 7) = Run.done 7 := rfl

end Core
