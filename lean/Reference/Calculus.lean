namespace Core

inductive Atom where
  | int
  deriving DecidableEq, Repr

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

inductive HostOp where
  | print
  | read
  | write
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
  | input : Raw
  | reply : Atom → Nat → Raw
  | fnOf : Atom → Raw → Raw
  | host : HostOp → Bool → Raw
  deriving DecidableEq, Repr

def Raw.lift (c : Nat) : Raw → Raw
  | .name n => if n < c then .name n else .name (n + 1)
  | .fn b => .fn (b.lift (c + 1))
  | .fnPair b => .fnPair (b.lift (c + 2))
  | .fnOf a b => .fnOf a (b.lift c)
  | .block f g => .block (f.lift c) (g.lift c)
  | .app f v => .app (f.lift c) (v.lift c)
  | .pair u v => .pair (u.lift c) (v.lift c)
  | .define v b => .define (v.lift (c + 1)) (b.lift (c + 1))
  | t => t

def Raw.liftReply (c : Nat) : Raw → Raw
  | .reply a n => if n < c then .reply a n else .reply a (n + 1)
  | .fn b => .fn (b.liftReply c)
  | .fnPair b => .fnPair (b.liftReply c)
  | .fnOf a b => .fnOf a (b.liftReply (c + 1))
  | .block f g => .block (f.liftReply c) (g.liftReply c)
  | .app f v => .app (f.liftReply c) (v.liftReply c)
  | .pair u v => .pair (u.liftReply c) (v.liftReply c)
  | .define v b => .define (v.liftReply c) (b.liftReply c)
  | t => t

def Raw.subst : Raw → Nat → Raw → Raw
  | .name n, j, s => if n = j then s else if n > j then .name (n - 1) else .name n
  | .fn b, j, s => .fn (b.subst (j + 1) (s.lift 0))
  | .fnPair b, j, s => .fnPair (b.subst (j + 2) ((s.lift 0).lift 0))
  | .fnOf a b, j, s => .fnOf a (b.subst j (s.liftReply 0))
  | .block f g, j, s => .block (f.subst j s) (g.subst j s)
  | .app f v, j, s => .app (f.subst j s) (v.subst j s)
  | .pair u v, j, s => .pair (u.subst j s) (v.subst j s)
  | .define v b, j, s => .define (v.subst (j + 1) (s.lift 0)) (b.subst (j + 1) (s.lift 0))
  | t, _, _ => t

def Raw.substReply : Raw → Nat → Raw → Raw
  | .reply a n, j, s => if n = j then s else if n > j then .reply a (n - 1) else .reply a n
  | .fn b, j, s => .fn (b.substReply j (s.lift 0))
  | .fnPair b, j, s => .fnPair (b.substReply j ((s.lift 0).lift 0))
  | .fnOf a b, j, s => .fnOf a (b.substReply (j + 1) (s.liftReply 0))
  | .block f g, j, s => .block (f.substReply j s) (g.substReply j s)
  | .app f v, j, s => .app (f.substReply j s) (v.substReply j s)
  | .pair u v, j, s => .pair (u.substReply j s) (v.substReply j s)
  | .define v b, j, s => .define (v.substReply j (s.lift 0)) (b.substReply j (s.lift 0))
  | t, _, _ => t

def Raw.hold (a : Atom) (b : Raw) : Raw := (b.liftReply 0).subst 0 (.reply a 0)

def Raw.byteCheck : Raw :=
  .fn (.app (.fnPair (.name 1)) (.app (.block (.fn (.name 0)) .noArms) (.app (.op .atMost)
    (.pair (.app (.fnPair (.name 1)) (.app (.block (.fn (.name 0)) .noArms)
      (.app (.op .atLeast) (.pair (.app .int (.name 0)) (.lit 0))))) (.lit 255)))))

def Raw.bytesBody : Raw :=
  .block (.fn (.app .first (.app .unitMap (.name 0))))
    (.fnPair (.app .second (.pair (.app Raw.byteCheck (.name 1)) (.app (.name 2) (.name 0)))))

def HostOp.check : HostOp → Raw
  | .read => .define Raw.bytesBody Raw.bytesBody
  | _ => .unitMap

def Raw.guarded (h : HostOp) (b : Raw) : Raw :=
  .fn (.app ((Raw.fn b).lift 0) (.app h.check (.name 0)))

def Atom.fits : Atom → Raw → Bool
  | .int, .lit _ => true
  | .int, .reply _ _ => true
  | .int, _ => false

end Core
