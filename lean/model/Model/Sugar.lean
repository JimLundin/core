import Model.Effects

namespace Core

namespace Sugar

variable {T A B C : Type}

abbrev ListS (T : Type) : Type := Sum Unit T

abbrev ListP (T : Type) : ListS T → Type := typeCases (fun _ => Empty) (fun _ => Unit)

abbrev ListOf (T : Type) : Type := W (ListS T) (ListP T)

def nil : ListOf T := .mk (.inl ()) fromEmpty

def cons (head : T) (tail : ListOf T) : ListOf T := .mk (.inr head) (fun _ => tail)

def lit : List T → ListOf T
  | [] => nil
  | a :: rest => cons a (lit rest)

def append (xs ys : ListOf T) : ListOf T :=
  W.fold (fun s => sumElim (C := fun s => (ListP T s → ListOf T) → ListOf T)
    (fun _ _ => ys) (fun head results => cons head (results ())) s) xs

def listCase (onNil : C) (onCons : T → ListOf T → C) (xs : ListOf T) : C :=
  sumElim (C := fun s => (ListP T s → ListOf T) → C)
    (fun _ _ => onNil) (fun head parts => onCons head (parts ())) xs.out.1 xs.out.2

theorem lit_nil : lit ([] : List T) = nil := rfl

theorem lit_cons (a : T) (rest : List T) : lit (a :: rest) = cons a (lit rest) := rfl

theorem append_nil (ys : ListOf T) : append nil ys = ys := rfl

theorem append_cons (a : T) (xs ys : ListOf T) :
    append (cons a xs) ys = cons a (append xs ys) := rfl

theorem append_lit : (xs ys : List T) → append (lit xs) (lit ys) = lit (xs ++ ys)
  | [], _ => rfl
  | a :: rest, ys => by
      show cons a (append (lit rest) (lit ys)) = cons a (lit (rest ++ ys))
      rw [append_lit rest ys]

theorem listCase_nil (onNil : C) (onCons : T → ListOf T → C) :
    listCase onNil onCons nil = onNil := rfl

theorem listCase_cons (onNil : C) (onCons : T → ListOf T → C) (a : T) (xs : ListOf T) :
    listCase onNil onCons (cons a xs) = onCons a xs := rfl

def whenEq [DecidableEq T] (n : T) (p : Run.Failing C) (m : T) : Run.Failing C :=
  if m = n then p else Run.fail

theorem whenEq_same [DecidableEq T] (n : T) (p : Run.Failing C) : whenEq n p n = p :=
  by simp [whenEq]

theorem whenEq_other [DecidableEq T] (n m : T) (p : Run.Failing C) (h : m ≠ n) :
    whenEq n p m = Run.fail :=
  by simp [whenEq, h]

def matchFirst (p : A → Run.Failing C) : Sum A B → Run.Failing C :=
  sumElim p (fun _ => Run.fail)

def matchSecond (p : B → Run.Failing C) : Sum A B → Run.Failing C :=
  sumElim (fun _ => Run.fail) p

theorem matchFirst_same (p : A → Run.Failing C) (u : A) :
    matchFirst (B := B) p (.inl u) = p u := rfl

theorem matchFirst_other (p : A → Run.Failing C) (u : B) :
    matchFirst p (.inr u) = Run.fail := rfl

theorem matchSecond_same (p : B → Run.Failing C) (u : B) :
    matchSecond (A := A) p (.inr u) = p u := rfl

theorem matchSecond_other (p : B → Run.Failing C) (u : A) :
    matchSecond p (.inl u) = Run.fail := rfl

theorem arms_in_order (p : A → Run.Failing C) (q : B → Run.Failing C) :
    (s : Sum A B) → Run.orElse (matchFirst p s) (matchSecond q s) = sumElim (C := fun _ => Run.Failing C) p q s
  | .inl u => by
      show Run.orElse (p u) Run.fail = p u
      exact Run.orElse_fail (p u)
  | .inr _ => rfl

theorem same_body (body : C) : (s : Sum A B) → sumElim (C := fun _ => C) (fun _ => body) (fun _ => body) s = body
  | .inl _ => rfl
  | .inr _ => rfl

def andThen {Ops : Type} {Reply : Ops → Type} (c : Run Ops Reply A) (rest : Run Ops Reply B) :
    Run Ops Reply B :=
  Run.bind c (fun _ => rest)

theorem andThen_done {Ops : Type} {Reply : Ops → Type} (a : A) (rest : Run Ops Reply B) :
    andThen (Run.done a) rest = rest := rfl

end Sugar

end Core
