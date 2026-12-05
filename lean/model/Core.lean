namespace Core

universe u

abbrev Scope := Type 1

abbrev Fam (Γ : Scope) := Γ → Type

abbrev Scope.val (Γ : Scope) (A : Fam Γ) : Scope := (ρ : Γ) × A ρ

abbrev Scope.ty (Γ : Scope) : Scope := Γ × Type

def typeCases {A B : Type} (P : A → Type) (Q : B → Type) : Sum A B → Type
  | .inl x => P x
  | .inr y => Q y

def sumElim {A B : Type} {C : Sum A B → Type u}
    (p : (x : A) → C (.inl x)) (q : (y : B) → C (.inr y)) : (s : Sum A B) → C s
  | .inl x => p x
  | .inr y => q y

def fromEmpty {C : Type} : Empty → C := fun e => nomatch e

inductive W (S : Type) (P : S → Type) : Type where
  | mk (s : S) (parts : P s → W S P) : W S P

def W.fold {S : Type} {P : S → Type} {C : Type u} (step : (s : S) → (P s → C) → C) : W S P → C
  | .mk s parts => step s (fun p => W.fold step (parts p))

abbrev Scope.big (Γ : Scope) (K : Γ → Type 1) : Scope := (ρ : Γ) × K ρ

def W.out {S : Type} {P : S → Type} : W S P → (s : S) × (P s → W S P)
  | .mk s parts => ⟨s, parts⟩

theorem W.fold_unique {S : Type} {P : S → Type} {C : Type u}
    (step : (s : S) → (P s → C) → C) (g : W S P → C)
    (h : ∀ s parts, g (.mk s parts) = step s (fun p => g (parts p))) :
    ∀ w, g w = W.fold step w
  | .mk s parts => by
      have ih : (fun p => g (parts p)) = (fun p => W.fold step (parts p)) :=
        funext fun p => W.fold_unique step g h (parts p)
      show g (.mk s parts) = step s (fun p => W.fold step (parts p))
      rw [h, ih]

mutual
    inductive TyTm : (Γ : Scope) → Fam Γ → Type 2 where
    | int {Γ : Scope} : TyTm Γ (fun _ => Int)
        | unit {Γ : Scope} : TyTm Γ (fun _ => Unit)
        | empty {Γ : Scope} : TyTm Γ (fun _ => Empty)
        | fn {Γ : Scope} {A : Fam Γ} {B : Fam (Γ.val A)} :
        TyTm Γ A → TyTm (Γ.val A) B → TyTm Γ (fun ρ => (x : A ρ) → B ⟨ρ, x⟩)
        | prod {Γ : Scope} {A : Fam Γ} {B : Fam (Γ.val A)} :
        TyTm Γ A → TyTm (Γ.val A) B → TyTm Γ (fun ρ => (x : A ρ) × B ⟨ρ, x⟩)
        | sum {Γ : Scope} {A B : Fam Γ} :
        TyTm Γ A → TyTm Γ B → TyTm Γ (fun ρ => Sum (A ρ) (B ρ))
        | slot {Γ : Scope} : TyTm Γ.ty (fun p => p.2)
        | underVal {Γ : Scope} {A B : Fam Γ} : TyTm Γ B → TyTm (Γ.val A) (fun p => B p.1)
        | underTy {Γ : Scope} {B : Fam Γ} : TyTm Γ B → TyTm Γ.ty (fun p => B p.1)
        | cases {Γ : Scope} {A B : Fam Γ} {P : Fam (Γ.val A)} {Q : Fam (Γ.val B)} :
        TyTm (Γ.val A) P → TyTm (Γ.val B) Q →
        TyTm (Γ.val (fun ρ => Sum (A ρ) (B ρ)))
          (fun e => typeCases (fun x => P ⟨e.1, x⟩) (fun y => Q ⟨e.1, y⟩) e.2)
        | at {Γ : Scope} {A : Fam Γ} {P : Fam (Γ.val A)} {u : (ρ : Γ) → A ρ} :
        TyTm (Γ.val A) P → Tm Γ A u → TyTm Γ (fun ρ => P ⟨ρ, u ρ⟩)
        | w {Γ : Scope} {S : Fam Γ} {P : Fam (Γ.val S)} :
        TyTm Γ S → TyTm (Γ.val S) P → TyTm Γ (fun ρ => W (S ρ) (fun s => P ⟨ρ, s⟩))
        | underBig {Γ : Scope} {K : Γ → Type 1} {B : Fam Γ} :
        TyTm Γ B → TyTm (Γ.big K) (fun e => B e.1)
        | part {Γ : Scope} {Q : Fam Γ} {u : (e : Γ.big (fun ρ => Q ρ → Type)) → Q e.1} :
        Tm (Γ.big (fun ρ => Q ρ → Type)) (fun e => Q e.1) u →
        TyTm (Γ.big (fun ρ => Q ρ → Type)) (fun e => e.2 (u e))
        | casesUnder {Γ : Scope} {A B : Fam Γ} {K : Γ.val (fun ρ => Sum (A ρ) (B ρ)) → Type 1}
        {Pf : Fam ((Γ.val A).big (fun e => K ⟨e.1, .inl e.2⟩))}
        {Qf : Fam ((Γ.val B).big (fun e => K ⟨e.1, .inr e.2⟩))} :
        TyTm ((Γ.val A).big (fun e => K ⟨e.1, .inl e.2⟩)) Pf →
        TyTm ((Γ.val B).big (fun e => K ⟨e.1, .inr e.2⟩)) Qf →
        TyTm ((Γ.val (fun ρ => Sum (A ρ) (B ρ))).big K)
          (fun q => sumElim (C := fun s => K ⟨q.1.1, s⟩ → Type)
            (fun x k => Pf ⟨⟨q.1.1, x⟩, k⟩) (fun y k => Qf ⟨⟨q.1.1, y⟩, k⟩) q.1.2 q.2)
        | fold {Γ : Scope} {S : Fam Γ} {P : Fam (Γ.val S)}
        {F : Fam ((Γ.val S).big (fun e => P e → Type))} :
        TyTm ((Γ.val S).big (fun e => P e → Type)) F →
        TyTm (Γ.val (fun ρ => W (S ρ) (fun s => P ⟨ρ, s⟩)))
          (fun e => W.fold (fun s parts => F ⟨⟨e.1, s⟩, parts⟩) e.2)
        | fill {Γ : Scope} {F : Fam Γ.ty} {T : Fam Γ} :
        TyTm Γ.ty F → TyTm Γ T → TyTm Γ (fun ρ => F (ρ, T ρ))

    inductive Tm : (Γ : Scope) → (A : Fam Γ) → ((ρ : Γ) → A ρ) → Type 2 where
        | here {Γ : Scope} {A : Fam Γ} : Tm (Γ.val A) (fun p => A p.1) (fun p => p.2)
        | underVal {Γ : Scope} {A B : Fam Γ} {b : (ρ : Γ) → B ρ} :
        Tm Γ B b → Tm (Γ.val A) (fun p => B p.1) (fun p => b p.1)
        | underTy {Γ : Scope} {B : Fam Γ} {b : (ρ : Γ) → B ρ} :
        Tm Γ B b → Tm Γ.ty (fun p => B p.1) (fun p => b p.1)
        | underBig {Γ : Scope} {K : Γ → Type 1} {B : Fam Γ} {b : (ρ : Γ) → B ρ} :
        Tm Γ B b → Tm (Γ.big K) (fun e => B e.1) (fun e => b e.1)
    | lit {Γ : Scope} (n : Int) : Tm Γ (fun _ => Int) (fun _ => n)
        | unit {Γ : Scope} : Tm Γ (fun _ => Unit) (fun _ => ())
        | fn {Γ : Scope} {A : Fam Γ} {B : Fam (Γ.val A)} {b : (p : Γ.val A) → B p} :
        Tm (Γ.val A) B b → Tm Γ (fun ρ => (x : A ρ) → B ⟨ρ, x⟩) (fun ρ x => b ⟨ρ, x⟩)
    | bind {Γ : Scope} {A : Fam Γ} {B : Fam (Γ.val A)}
        {v : (ρ : Γ) → A ρ} {b : (p : Γ.val A) → B p} :
        Tm Γ A v → Tm (Γ.val A) B b → Tm Γ (fun ρ => B ⟨ρ, v ρ⟩) (fun ρ => b ⟨ρ, v ρ⟩)
        | app {Γ : Scope} {A : Fam Γ} {B : Fam (Γ.val A)}
        {f : (ρ : Γ) → (x : A ρ) → B ⟨ρ, x⟩} {u : (ρ : Γ) → A ρ} :
        Tm Γ (fun ρ => (x : A ρ) → B ⟨ρ, x⟩) f → Tm Γ A u →
        Tm Γ (fun ρ => B ⟨ρ, u ρ⟩) (fun ρ => f ρ (u ρ))
        | pair {Γ : Scope} {A : Fam Γ} {B : Fam (Γ.val A)}
        {u : (ρ : Γ) → A ρ} {v : (ρ : Γ) → B ⟨ρ, u ρ⟩} :
        Tm Γ A u → Tm Γ (fun ρ => B ⟨ρ, u ρ⟩) v →
        Tm Γ (fun ρ => (x : A ρ) × B ⟨ρ, x⟩) (fun ρ => ⟨u ρ, v ρ⟩)
        | fnProd {Γ : Scope} {A : Fam Γ} {B : Fam (Γ.val A)} {C : Fam ((Γ.val A).val B)}
        {c : (q : (Γ.val A).val B) → C q} :
        Tm ((Γ.val A).val B) C c →
        Tm Γ (fun ρ => (p : (x : A ρ) × B ⟨ρ, x⟩) → C ⟨⟨ρ, p.1⟩, p.2⟩)
          (fun ρ p => c ⟨⟨ρ, p.1⟩, p.2⟩)
        | left {Γ : Scope} {A B : Fam Γ} :
        Tm Γ (fun ρ => A ρ → Sum (A ρ) (B ρ)) (fun _ => Sum.inl)
        | right {Γ : Scope} {A B : Fam Γ} :
        Tm Γ (fun ρ => B ρ → Sum (A ρ) (B ρ)) (fun _ => Sum.inr)
        | fnSum {Γ : Scope} {A B : Fam Γ} {C : Fam (Γ.val (fun ρ => Sum (A ρ) (B ρ)))}
        {p : (e : Γ.val A) → C ⟨e.1, .inl e.2⟩} {q : (e : Γ.val B) → C ⟨e.1, .inr e.2⟩} :
        Tm (Γ.val A) (fun e => C ⟨e.1, .inl e.2⟩) p → Tm (Γ.val B) (fun e => C ⟨e.1, .inr e.2⟩) q →
        Tm Γ (fun ρ => (s : Sum (A ρ) (B ρ)) → C ⟨ρ, s⟩)
          (fun ρ => sumElim (C := fun s => C ⟨ρ, s⟩) (fun x => p ⟨ρ, x⟩) (fun y => q ⟨ρ, y⟩))
        | fnEmpty {Γ : Scope} {C : Fam Γ} : Tm Γ (fun ρ => Empty → C ρ) (fun _ => fromEmpty)
        | sup {Γ : Scope} {S : Fam Γ} {P : Fam (Γ.val S)} {s : (ρ : Γ) → S ρ}
        {parts : (ρ : Γ) → P ⟨ρ, s ρ⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)} :
        Tm Γ S s → Tm Γ (fun ρ => P ⟨ρ, s ρ⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)) parts →
        Tm Γ (fun ρ => W (S ρ) (fun x => P ⟨ρ, x⟩)) (fun ρ => .mk (s ρ) (parts ρ))
        | fold {Γ : Scope} {S : Fam Γ} {P : Fam (Γ.val S)} {C : Fam Γ}
        {step : (q : (Γ.val S).val (fun e => P e → C e.1)) → C q.1.1} :
        Tm ((Γ.val S).val (fun e => P e → C e.1)) (fun q => C q.1.1) step →
        Tm Γ (fun ρ => W (S ρ) (fun x => P ⟨ρ, x⟩) → C ρ)
          (fun ρ => W.fold (fun s results => step ⟨⟨ρ, s⟩, results⟩))
        | out {Γ : Scope} {S : Fam Γ} {P : Fam (Γ.val S)}
        {w : (ρ : Γ) → W (S ρ) (fun x => P ⟨ρ, x⟩)} :
        Tm Γ (fun ρ => W (S ρ) (fun x => P ⟨ρ, x⟩)) w →
        Tm Γ (fun ρ => (s : S ρ) × (P ⟨ρ, s⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)))
          (fun ρ => (w ρ).out)
    | add {Γ : Scope} : Tm Γ (fun _ => (_ : Int) × Int → Int) (fun _ p => p.1 + p.2)
        | fill {Γ : Scope} {B : Fam Γ.ty} {b : (p : Γ.ty) → B p} {T : Fam Γ} :
        Tm Γ.ty B b → TyTm Γ T → Tm Γ (fun ρ => B (ρ, T ρ)) (fun ρ => b (ρ, T ρ))
end

def Tm.den {Γ : Scope} {A : Fam Γ} {a : (ρ : Γ) → A ρ} (_ : Tm Γ A a) : (ρ : Γ) → A ρ := a

def TyTm.den {Γ : Scope} {A : Fam Γ} (_ : TyTm Γ A) : Fam Γ := A

variable {Γ : Scope} {A : Fam Γ}

theorem S_D {B : Fam (Γ.val A)} {b : (p : Γ.val A) → B p} {u : (ρ : Γ) → A ρ}
    (body : Tm (Γ.val A) B b) (v : Tm Γ A u) :
    (Tm.app (.fn body) v).den = fun ρ => body.den ⟨ρ, v.den ρ⟩ := rfl

theorem S_D_pair {B : Fam (Γ.val A)} {C : Fam ((Γ.val A).val B)} {c : (q : (Γ.val A).val B) → C q}
    {u : (ρ : Γ) → A ρ} {w : (ρ : Γ) → B ⟨ρ, u ρ⟩}
    (body : Tm ((Γ.val A).val B) C c) (x : Tm Γ A u) (y : Tm Γ (fun ρ => B ⟨ρ, u ρ⟩) w) :
    (Tm.app (B := fun e => C ⟨⟨e.1, e.2.1⟩, e.2.2⟩) (.fnProd body) (.pair x y)).den = fun ρ => body.den ⟨⟨ρ, x.den ρ⟩, y.den ρ⟩ := rfl

theorem B_first {B : Fam Γ} {C : Fam (Γ.val (fun ρ => Sum (A ρ) (B ρ)))}
    {p : (e : Γ.val A) → C ⟨e.1, .inl e.2⟩} {q : (e : Γ.val B) → C ⟨e.1, .inr e.2⟩}
    {u : (ρ : Γ) → A ρ}
    (pt : Tm (Γ.val A) (fun e => C ⟨e.1, .inl e.2⟩) p)
    (qt : Tm (Γ.val B) (fun e => C ⟨e.1, .inr e.2⟩) q) (ut : Tm Γ A u) :
    (Tm.app (.fnSum pt qt) (Tm.app (B := fun e => Sum (A e.1) (B e.1)) .left ut)).den
      = fun ρ => pt.den ⟨ρ, ut.den ρ⟩ := rfl

theorem B_second {B : Fam Γ} {C : Fam (Γ.val (fun ρ => Sum (A ρ) (B ρ)))}
    {p : (e : Γ.val A) → C ⟨e.1, .inl e.2⟩} {q : (e : Γ.val B) → C ⟨e.1, .inr e.2⟩}
    {u : (ρ : Γ) → B ρ}
    (pt : Tm (Γ.val A) (fun e => C ⟨e.1, .inl e.2⟩) p)
    (qt : Tm (Γ.val B) (fun e => C ⟨e.1, .inr e.2⟩) q) (ut : Tm Γ B u) :
    (Tm.app (.fnSum pt qt) (Tm.app (B := fun e => Sum (A e.1) (B e.1)) .right ut)).den
      = fun ρ => qt.den ⟨ρ, ut.den ρ⟩ := rfl

theorem E {B : Fam (Γ.val A)} {f : (ρ : Γ) → (x : A ρ) → B ⟨ρ, x⟩}
    (ft : Tm Γ (fun ρ => (x : A ρ) → B ⟨ρ, x⟩) f) :
    (fun ρ x => ft.den ρ x) = ft.den := rfl

theorem D_rec {S : Fam Γ} {P : Fam (Γ.val S)} {C : Fam Γ}
    {step : (q : (Γ.val S).val (fun e => P e → C e.1)) → C q.1.1}
    {s : (ρ : Γ) → S ρ} {parts : (ρ : Γ) → P ⟨ρ, s ρ⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)}
    (stepT : Tm ((Γ.val S).val (fun e => P e → C e.1)) (fun q => C q.1.1) step)
    (st : Tm Γ S s) (pt : Tm Γ (fun ρ => P ⟨ρ, s ρ⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)) parts) :
    (Tm.app (B := fun e => C e.1) (.fold stepT) (.sup st pt)).den
      = fun ρ => stepT.den ⟨⟨ρ, st.den ρ⟩, fun p => (Tm.fold stepT).den ρ (pt.den ρ p)⟩ := rfl

theorem fill_type {B : Fam Γ.ty} {b : (p : Γ.ty) → B p} {T : Fam Γ}
    (body : Tm Γ.ty B b) (ty : TyTm Γ T) :
    (Tm.fill body ty).den = fun ρ => body.den (ρ, ty.den ρ) := rfl

theorem cases_first {B : Fam Γ} {P : Fam (Γ.val A)} {Q : Fam (Γ.val B)} {u : (ρ : Γ) → A ρ}
    (pt : TyTm (Γ.val A) P) (qt : TyTm (Γ.val B) Q) (ut : Tm Γ A u) :
    (TyTm.at (.cases pt qt) (Tm.app (B := fun e => Sum (A e.1) (B e.1)) .left ut)).den
      = (TyTm.at pt ut).den := rfl

theorem D_rec_type {S : Fam Γ} {P : Fam (Γ.val S)}
    {F : Fam ((Γ.val S).big (fun e => P e → Type))}
    {s : (ρ : Γ) → S ρ} {parts : (ρ : Γ) → P ⟨ρ, s ρ⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)}
    (stepT : TyTm ((Γ.val S).big (fun e => P e → Type)) F)
    (st : Tm Γ S s) (pt : Tm Γ (fun ρ => P ⟨ρ, s ρ⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)) parts) :
    (TyTm.at (.fold stepT) (.sup st pt)).den
      = fun ρ => stepT.den ⟨⟨ρ, st.den ρ⟩,
          fun p => W.fold (fun s' parts' => F ⟨⟨ρ, s'⟩, parts'⟩) (pt.den ρ p)⟩ := rfl

theorem out_sup {S : Fam Γ} {P : Fam (Γ.val S)}
    {s : (ρ : Γ) → S ρ} {parts : (ρ : Γ) → P ⟨ρ, s ρ⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)}
    (st : Tm Γ S s) (pt : Tm Γ (fun ρ => P ⟨ρ, s ρ⟩ → W (S ρ) (fun x => P ⟨ρ, x⟩)) parts) :
    (Tm.out (.sup st pt)).den = fun ρ => ⟨st.den ρ, pt.den ρ⟩ := rfl

theorem S {B : Fam (Γ.val A)} {b : (p : Γ.val A) → B p} {u : (ρ : Γ) → A ρ}
    (body : Tm (Γ.val A) B b) (v : Tm Γ A u) :
    (Tm.app (.fn body) v).den = (Tm.bind v body).den := rfl

theorem D {B : Fam (Γ.val A)} {b : (p : Γ.val A) → B p} {u : (ρ : Γ) → A ρ}
    (body : Tm (Γ.val A) B b) (v : Tm Γ A u) :
    (Tm.bind v body).den = fun ρ => body.den ⟨ρ, v.den ρ⟩ := rfl

theorem D_rec_unique {S : Fam Γ} {P : Fam (Γ.val S)} {C : Fam Γ}
    {step : (q : (Γ.val S).val (fun e => P e → C e.1)) → C q.1.1}
    (stepT : Tm ((Γ.val S).val (fun e => P e → C e.1)) (fun q => C q.1.1) step)
    (ρ : Γ) (g : W (S ρ) (fun x => P ⟨ρ, x⟩) → C ρ)
    (h : ∀ s parts, g (.mk s parts) = step ⟨⟨ρ, s⟩, fun p => g (parts p)⟩) :
    g = (Tm.fold stepT).den ρ :=
  funext (W.fold_unique (S := S ρ) (P := fun x => P ⟨ρ, x⟩) (C := C ρ)
    (fun s results => step ⟨⟨ρ, s⟩, results⟩) g h)

theorem D_rec_type_unique {S : Fam Γ} {P : Fam (Γ.val S)}
    {F : Fam ((Γ.val S).big (fun e => P e → Type))}
    (stepT : TyTm ((Γ.val S).big (fun e => P e → Type)) F)
    (ρ : Γ) (g : W (S ρ) (fun x => P ⟨ρ, x⟩) → Type)
    (h : ∀ s parts, g (.mk s parts) = F ⟨⟨ρ, s⟩, fun p => g (parts p)⟩) :
    (fun w => g w) = fun w => (TyTm.fold stepT).den ⟨ρ, w⟩ :=
  funext (W.fold_unique (S := S ρ) (P := fun x => P ⟨ρ, x⟩) (C := Type)
    (fun s parts => F ⟨⟨ρ, s⟩, parts⟩) g h)

theorem consistent :
    (Tm.lit (Γ := PUnit) 0).den ⟨⟩ ≠ (Tm.lit (Γ := PUnit) 1).den ⟨⟩ := by
  show (0 : Int) ≠ 1
  decide

end Core
