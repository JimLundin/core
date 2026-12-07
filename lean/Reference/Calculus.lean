namespace Core

inductive Raw where
  | name (index : Nat)
  | index (label : String)
  | fn (body : Raw)
  | empty
  | entry (label : String) (value rest : Raw)
  | app (function argument : Raw)
  | define (value body : Raw)
  deriving DecidableEq, Repr

def Raw.lift (c : Nat) : Raw → Raw
  | .name n => if n < c then .name n else .name (n + 1)
  | .fn b => .fn (b.lift (c + 1))
  | .entry label value rest => .entry label (value.lift c) (rest.lift c)
  | .app f v => .app (f.lift c) (v.lift c)
  | .define v b => .define (v.lift (c + 1)) (b.lift (c + 1))
  | t => t

def Raw.subst : Raw → Nat → Raw → Raw
  | .name n, j, s => if n = j then s else if n > j then .name (n - 1) else .name n
  | .fn b, j, s => .fn (b.subst (j + 1) (s.lift 0))
  | .entry label value rest, j, s => .entry label (value.subst j s) (rest.subst j s)
  | .app f v, j, s => .app (f.subst j s) (v.subst j s)
  | .define v b, j, s => .define (v.subst (j + 1) (s.lift 0)) (b.subst (j + 1) (s.lift 0))
  | t, _, _ => t

end Core
