namespace Core

inductive Raw where
  | name (index : Nat)
  | closed (label : String) (content : Raw)
  | opened (label : String) (body : Raw)
  | zero
  | sum (left right : Raw)
  | one
  | product (left right : Raw)
  | meet (left right : Raw)
  deriving DecidableEq, Repr

def Raw.lift (c : Nat) : Raw → Raw
  | .name n => if n < c then .name n else .name (n + 1)
  | .closed label content => .closed label (content.lift (c + 1))
  | .opened label body => .opened label (body.lift (c + 1))
  | .sum left right => .sum (left.lift c) (right.lift c)
  | .product left right => .product (left.lift c) (right.lift c)
  | .meet left right => .meet (left.lift c) (right.lift c)
  | .zero => .zero
  | .one => .one

def Raw.bareOpen (label : String) (body : Raw) : Raw :=
  .opened label (body.lift 0)

def Raw.bareClose (label : String) (content : Raw) : Raw :=
  .closed label (content.lift 0)

def Raw.subst : Raw → Nat → Raw → Raw
  | .name n, j, s => if n = j then s else if n > j then .name (n - 1) else .name n
  | .closed label content, j, s => .closed label (content.subst (j + 1) (s.lift 0))
  | .opened label body, j, s => .opened label (body.subst (j + 1) (s.lift 0))
  | .sum left right, j, s => .sum (left.subst j s) (right.subst j s)
  | .product left right, j, s => .product (left.subst j s) (right.subst j s)
  | .meet left right, j, s => .meet (left.subst j s) (right.subst j s)
  | .zero, _, _ => .zero
  | .one, _, _ => .one

def Raw.held (label : String) (content : Raw) : Raw :=
  content.subst 0 (.closed label content)

def Raw.uses (j : Nat) : Raw → Bool
  | .name n => n == j
  | .closed _ content => content.uses (j + 1)
  | .opened _ body => body.uses (j + 1)
  | .sum left right => left.uses j || right.uses j
  | .product left right => left.uses j || right.uses j
  | .meet left right => left.uses j || right.uses j
  | .zero => false
  | .one => false

end Core
