namespace Core

inductive Raw where
  | name (index : Nat)
  | filled (label : String) (content : Raw)
  | opened (label : String) (body : Raw)
  | empty
  | merge (left right : Raw)
  | app (function argument : Raw)
  | define (value body : Raw)
  deriving DecidableEq, Repr

def Raw.lift (c : Nat) : Raw → Raw
  | .name n => if n < c then .name n else .name (n + 1)
  | .filled label content => .filled label (content.lift c)
  | .opened label body => .opened label (body.lift (c + 1))
  | .merge left right => .merge (left.lift c) (right.lift c)
  | .app f v => .app (f.lift c) (v.lift c)
  | .define v b => .define (v.lift (c + 1)) (b.lift (c + 1))
  | .empty => .empty

def Raw.subst : Raw → Nat → Raw → Raw
  | .name n, j, s => if n = j then s else if n > j then .name (n - 1) else .name n
  | .filled label content, j, s => .filled label (content.subst j s)
  | .opened label body, j, s => .opened label (body.subst (j + 1) (s.lift 0))
  | .merge left right, j, s => .merge (left.subst j s) (right.subst j s)
  | .app f v, j, s => .app (f.subst j s) (v.subst j s)
  | .define v b, j, s => .define (v.subst (j + 1) (s.lift 0)) (b.subst (j + 1) (s.lift 0))
  | .empty, _, _ => .empty

end Core
