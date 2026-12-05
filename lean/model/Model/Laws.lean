import Model.Core

namespace Core

variable {Γ : Scope} {A : Fam Γ}

section laws
variable (A) (B C : Fam Γ)

abbrev Cur1 : Scope := Γ.val (fun ρ => ((_ : A ρ) × B ρ) → C ρ)
abbrev Cur2 : Scope := (Cur1 A B C).val (fun e => A e.1)
abbrev Cur3 : Scope := (Cur2 A B C).val (fun e => B e.1.1)

def curry : Tm Γ (fun ρ => (((_ : A ρ) × B ρ) → C ρ) → A ρ → B ρ → C ρ)
    (fun _ f x y => f ⟨x, y⟩) :=
  Tm.fn (A := fun (ρ : Γ) => ((_ : A ρ) × B ρ) → C ρ) (B := fun e => A e.1 → B e.1 → C e.1)
    (Tm.fn (A := fun (e : Cur1 A B C) => A e.1) (B := fun e => B e.1.1 → C e.1.1)
      (Tm.fn (A := fun (e : Cur2 A B C) => B e.1.1) (B := fun e => C e.1.1.1)
        (Tm.app (A := fun (e : Cur3 A B C) => (_ : A e.1.1.1) × B e.1.1.1) (B := fun e => C e.1.1.1.1)
          (.underVal (.underVal .here))
          (Tm.pair (A := fun (e : Cur3 A B C) => A e.1.1.1) (B := fun e => B e.1.1.1.1)
            (.underVal .here) .here))))

abbrev Unc1 : Scope := Γ.val (fun ρ => A ρ → B ρ → C ρ)
abbrev Unc2 : Scope := (Unc1 A B C).val (fun e => A e.1)
abbrev Unc3 : Scope := (Unc2 A B C).val (fun e => B e.1.1)

def uncurry : Tm Γ (fun ρ => (A ρ → B ρ → C ρ) → ((_ : A ρ) × B ρ) → C ρ)
    (fun _ g p => g p.1 p.2) :=
  Tm.fn (A := fun (ρ : Γ) => A ρ → B ρ → C ρ) (B := fun e => ((_ : A e.1) × B e.1) → C e.1)
    (Tm.fnProd (A := fun (e : Unc1 A B C) => A e.1) (B := fun e => B e.1.1) (C := fun e => C e.1.1.1)
      (Tm.app (A := fun (e : Unc3 A B C) => B e.1.1.1) (B := fun e => C e.1.1.1.1)
        (Tm.app (A := fun (e : Unc3 A B C) => A e.1.1.1) (B := fun e => B e.1.1.1.1 → C e.1.1.1.1)
          (.underVal (.underVal .here)) (.underVal .here))
        .here))

theorem uncurry_curry (ρ : Γ) (f : ((_ : A ρ) × B ρ) → C ρ) :
    (uncurry A B C).den ρ ((curry A B C).den ρ f) = f := rfl

theorem curry_uncurry (ρ : Γ) (g : A ρ → B ρ → C ρ) :
    (curry A B C).den ρ ((uncurry A B C).den ρ g) = g := rfl

abbrev Spl1 : Scope := Γ.val (fun ρ => Sum (A ρ) (B ρ) → C ρ)
abbrev Spl2a : Scope := (Spl1 A B C).val (fun e => A e.1)
abbrev Spl2b : Scope := (Spl1 A B C).val (fun e => B e.1)

def split : Tm Γ (fun ρ => (Sum (A ρ) (B ρ) → C ρ) → (_ : A ρ → C ρ) × (B ρ → C ρ))
    (fun _ f => ⟨fun x => f (.inl x), fun y => f (.inr y)⟩) :=
  Tm.fn (A := fun (ρ : Γ) => Sum (A ρ) (B ρ) → C ρ)
    (B := fun e => (_ : A e.1 → C e.1) × (B e.1 → C e.1))
    (Tm.pair (A := fun (e : Spl1 A B C) => A e.1 → C e.1) (B := fun e => B e.1.1 → C e.1.1)
      (Tm.fn (A := fun (e : Spl1 A B C) => A e.1) (B := fun e => C e.1.1)
        (Tm.app (A := fun (e : Spl2a A B C) => Sum (A e.1.1) (B e.1.1)) (B := fun e => C e.1.1.1)
          (.underVal .here)
          (Tm.app (A := fun (e : Spl2a A B C) => A e.1.1) (B := fun e => Sum (A e.1.1.1) (B e.1.1.1))
            (Tm.left (A := fun (e : Spl2a A B C) => A e.1.1) (B := fun e => B e.1.1)) .here)))
      (Tm.fn (A := fun (e : Spl1 A B C) => B e.1) (B := fun e => C e.1.1)
        (Tm.app (A := fun (e : Spl2b A B C) => Sum (A e.1.1) (B e.1.1)) (B := fun e => C e.1.1.1)
          (.underVal .here)
          (Tm.app (A := fun (e : Spl2b A B C) => B e.1.1) (B := fun e => Sum (A e.1.1.1) (B e.1.1.1))
            (Tm.right (A := fun (e : Spl2b A B C) => A e.1.1) (B := fun e => B e.1.1)) .here))))

abbrev Joi1 : Scope := Γ.val (fun ρ => A ρ → C ρ)
abbrev Joi2 : Scope := (Joi1 A C).val (fun e => B e.1 → C e.1)
abbrev Joi3a : Scope := (Joi2 A B C).val (fun e => A e.1.1)
abbrev Joi3b : Scope := (Joi2 A B C).val (fun e => B e.1.1)

def join : Tm Γ (fun ρ => ((_ : A ρ → C ρ) × (B ρ → C ρ)) → Sum (A ρ) (B ρ) → C ρ)
    (fun ρ p => sumElim (C := fun _ => C ρ) p.1 p.2) :=
  Tm.fnProd (A := fun (ρ : Γ) => A ρ → C ρ) (B := fun e => B e.1 → C e.1)
    (C := fun e => Sum (A e.1.1) (B e.1.1) → C e.1.1)
    (Tm.fnSum (A := fun (e : Joi2 A B C) => A e.1.1) (B := fun e => B e.1.1) (C := fun e => C e.1.1.1)
      (Tm.app (A := fun (e : Joi3a A B C) => A e.1.1.1) (B := fun e => C e.1.1.1.1)
        (.underVal (.underVal .here)) .here)
      (Tm.app (A := fun (e : Joi3b A B C) => B e.1.1.1) (B := fun e => C e.1.1.1.1)
        (.underVal .here) .here))

theorem join_split (ρ : Γ) (f : Sum (A ρ) (B ρ) → C ρ) :
    (join A B C).den ρ ((split A B C).den ρ f) = f := by
  funext s
  cases s <;> rfl

theorem split_join (ρ : Γ) (p : (_ : A ρ → C ρ) × (B ρ → C ρ)) :
    (split A B C).den ρ ((join A B C).den ρ p) = p := rfl

end laws

end Core
