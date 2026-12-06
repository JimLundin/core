namespace Core

inductive Op where
  | intAdd
  | intSub
  | intMul
  | intDiv
  | intMod
  | less
  | greater
  | atMost
  | atLeast
  | equal
  | differ
  deriving DecidableEq, Repr

inductive Raw where
  | name : Nat → Raw
  | fn : Raw → Raw
  | fnPair : Raw → Raw
  | block : Raw → Raw → Raw
  | noArms : Raw
  | app : Raw → Raw → Raw
  | pair : Raw → Raw → Raw
  | unit : Raw
  | first : Raw
  | second : Raw
  | define : Raw → Raw → Raw
  | fail : Raw
  | lit : Int → Raw
  | int : Raw
  | unitMap : Raw
  | op : Op → Raw
  deriving DecidableEq, Repr

def Raw.lift (c : Nat) : Raw → Raw
  | .name n => if n < c then .name n else .name (n + 1)
  | .fn b => .fn (b.lift (c + 1))
  | .fnPair b => .fnPair (b.lift (c + 2))
  | .block f g => .block (f.lift c) (g.lift c)
  | .app f v => .app (f.lift c) (v.lift c)
  | .pair u v => .pair (u.lift c) (v.lift c)
  | .define v b => .define (v.lift (c + 1)) (b.lift (c + 1))
  | t => t

def Raw.subst : Raw → Nat → Raw → Raw
  | .name n, j, s => if n = j then s else if n > j then .name (n - 1) else .name n
  | .fn b, j, s => .fn (b.subst (j + 1) (s.lift 0))
  | .fnPair b, j, s => .fnPair (b.subst (j + 2) ((s.lift 0).lift 0))
  | .block f g, j, s => .block (f.subst j s) (g.subst j s)
  | .app f v, j, s => .app (f.subst j s) (v.subst j s)
  | .pair u v, j, s => .pair (u.subst j s) (v.subst j s)
  | .define v b, j, s => .define (v.subst (j + 1) (s.lift 0)) (b.subst (j + 1) (s.lift 0))
  | t, _, _ => t

end Core
