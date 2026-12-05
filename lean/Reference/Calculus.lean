namespace Core

inductive Atom where
  | int
  deriving DecidableEq, Repr

inductive Op where
  | intAdd
  | intSub
  | intMul
  | less
  | greater
  | atMost
  | atLeast
  | equal
  | differ
  | textAdd
  | textLength
  | textFirst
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
  | orElse : Raw → Raw → Raw
  | lit : Int → Raw
  | str : String → Raw
  | int : Raw
  | text : Raw
  | unitMap : Raw
  | op : Op → Raw
  | input : Atom → Nat → Raw
  deriving DecidableEq, Repr

def Raw.lift (c : Nat) : Raw → Raw
  | .name n => if n < c then .name n else .name (n + 1)
  | .fn b => .fn (b.lift (c + 1))
  | .fnPair b => .fnPair (b.lift (c + 2))
  | .block f g => .block (f.lift c) (g.lift c)
  | .app f v => .app (f.lift c) (v.lift c)
  | .pair u v => .pair (u.lift c) (v.lift c)
  | .define v b => .define (v.lift (c + 1)) (b.lift (c + 1))
  | .orElse a b => .orElse (a.lift c) (b.lift c)
  | t => t

def Raw.subst : Raw → Nat → Raw → Raw
  | .name n, j, s => if n = j then s else if n > j then .name (n - 1) else .name n
  | .fn b, j, s => .fn (b.subst (j + 1) (s.lift 0))
  | .fnPair b, j, s => .fnPair (b.subst (j + 2) ((s.lift 0).lift 0))
  | .block f g, j, s => .block (f.subst j s) (g.subst j s)
  | .app f v, j, s => .app (f.subst j s) (v.subst j s)
  | .pair u v, j, s => .pair (u.subst j s) (v.subst j s)
  | .define v b, j, s => .define (v.subst (j + 1) (s.lift 0)) (b.subst (j + 1) (s.lift 0))
  | .orElse a b, j, s => .orElse (a.subst j s) (b.subst j s)
  | t, _, _ => t

def Raw.fill : Raw → Nat → Raw → Raw
  | .input a j, i, s => if j = i then s else .input a j
  | .fn b, i, s => .fn (b.fill i s)
  | .fnPair b, i, s => .fnPair (b.fill i s)
  | .block f g, i, s => .block (f.fill i s) (g.fill i s)
  | .app f v, i, s => .app (f.fill i s) (v.fill i s)
  | .pair u v, i, s => .pair (u.fill i s) (v.fill i s)
  | .define v b, i, s => .define (v.fill i s) (b.fill i s)
  | .orElse a b, i, s => .orElse (a.fill i s) (b.fill i s)
  | t, _, _ => t

def Atom.fits : Atom → Raw → Bool
  | .int, .lit _ => true
  | .int, _ => false

end Core
