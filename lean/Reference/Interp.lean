import Reference.Recursion

namespace Core

def Raw.isValue : Raw → Bool
  | .pair u v => u.isValue && v.isValue
  | .app .first v => v.isValue
  | .app .second v => v.isValue
  | .app _ _ => false
  | .define v b => v.isValue && b.isValue
  | .fail => false
  | _ => true

def Raw.waits : Raw → Bool
  | .name _ => true
  | .define _ _ => true
  | .pair u v => u.waits || v.waits
  | .app .first v => v.waits
  | .app .second v => v.waits
  | _ => false

inductive Val where
  | int : Int → Val
  | reply : Val
  | other : Val
  deriving DecidableEq, Repr

def Val.intLike : Val → Bool
  | .int _ => true
  | .reply => true
  | .other => false

inductive View where
  | one : Val → View
  | two : Val → Val → View
  deriving DecidableEq, Repr

def Raw.val : Raw → Val
  | .lit n => .int n
  | .reply _ _ => .reply
  | _ => .other

def Raw.view : Raw → View
  | .pair u v => .two u.val v.val
  | t => .one t.val

def Op.sorted (holds : Bool) (a b : Int) : Raw :=
  .app (if holds then .first else .second) (.pair (.lit a) (.lit b))

def Op.ints : Op → Int → Int → Raw
  | .intAdd, a, b => .lit (a + b)
  | .intSub, a, b => .lit (a - b)
  | .intMul, a, b => .lit (a * b)
  | .intDiv, a, b => if b = 0 then .fail else .lit (a.ediv b)
  | .intMod, a, b => if b = 0 then .fail else .lit (a.emod b)
  | .less, a, b => Op.sorted (decide (a < b)) a b
  | .greater, a, b => Op.sorted (decide (a > b)) a b
  | .atMost, a, b => Op.sorted (decide (a ≤ b)) a b
  | .atLeast, a, b => Op.sorted (decide (a ≥ b)) a b
  | .equal, a, b => Op.sorted (decide (a = b)) a b
  | .differ, a, b => Op.sorted (!decide (a = b)) a b

def Op.eval : Op → View → Option Raw
  | o, .two (.int a) (.int b) => some (o.ints a b)
  | _, .two a b => if a.intLike && b.intLike then none else some .fail
  | _, .one _ => some .fail

def Raw.settled : Raw → Bool
  | .name _ => false
  | .define _ _ => false
  | .input => false
  | .pair (.host _ false) _ => false
  | .pair (.name _) _ => false
  | .pair (.define _ _) _ => false
  | _ => true

def Raw.wrapped : Raw → Raw → Option Raw
  | .input, .fn b => some (.pair .input (.fnOf .int (b.hold .int)))
  | .pair (.host h false) a, .fn b =>
      if a.isValue then some (.pair (.pair (.host h true) a) (Raw.guarded h b)) else none
  | _, _ => none

def Raw.parts : Raw → Raw → Bool
  | .input, .fnOf _ _ => true
  | u, _ => u.settled

def Raw.shapeKnown : Raw → Bool
  | .name _ => false
  | .pair u v => u.parts v
  | _ => true

def Raw.apply : Raw → Raw → Option Raw
  | .fn b, v => some (b.subst 0 v)
  | .fnPair b, .pair u v => if u.parts v then some ((b.subst 0 (v.lift 0)).subst 0 u) else none
  | .block f _, .app .first u => some (.app f u)
  | .block _ g, .app .second u => some (.app g u)
  | .fnOf _ b, .lit n => some (b.substReply 0 (.lit n))
  | .fnOf _ b, .reply a n => some (b.substReply 0 (.reply a n))
  | .op o, v => if v.waits then none else o.eval v.view
  | .int, .lit n => some (.lit n)
  | .int, .reply .int i => some (.reply .int i)
  | .unitMap, .unit => some .unit
  | .first, _ => none
  | .second, _ => none
  | .name _, _ => none
  | .define _ _, _ => none
  | _, v => if v.waits then none else some .fail

def Raw.unfolds (asked : Bool) (v : Raw) : Bool := !asked || v.onSmallerParts

def Raw.stepIn (asked : Bool) : Raw → Option Raw
  | .app .fail _ => some .fail
  | .app _ .fail => some .fail
  | .pair .fail _ => some .fail
  | .pair _ .fail => some .fail
  | .define v b =>
      if v.isValue then some (b.subst 0 (.define v v))
      else
        match v.stepIn asked with
        | some v' => some (.define v' b)
        | none => (b.stepIn asked).map (.define v)
  | .app (.define v w) u =>
      if v.isValue && u.isValue && u.shapeKnown && v.unfolds asked then
        some (.app (w.subst 0 (.define v v)) u)
      else (u.stepIn asked).map (.app (.define v w))
  | .app .second (.pair o (.fn b)) =>
      if o = .fail then some (.app .second .fail)
      else
        match o.stepIn asked with
        | some o' => some (.app .second (.pair o' (.fn b)))
        | none =>
          match Raw.wrapped o (.fn b) with
          | some p => some (.app .second p)
          | none => (b.stepIn true).map fun b' ↦ .app .second (.pair o (.fn b'))
  | .app .second (.pair o (.fnOf a b)) =>
      if o = .fail then some (.app .second .fail)
      else
        match o.stepIn asked with
        | some o' => some (.app .second (.pair o' (.fnOf a b)))
        | none => (b.stepIn true).map fun b' ↦ .app .second (.pair o (.fnOf a b'))
  | .app .second (.pair o (.fnPair b)) =>
      if o = .fail then some (.app .second .fail)
      else
        match o.stepIn asked with
        | some o' => some (.app .second (.pair o' (.fnPair b)))
        | none => (b.stepIn true).map fun b' ↦ .app .second (.pair o (.fnPair b'))
  | .app f v =>
      match (if f.isValue && v.isValue then Raw.apply f v else none) with
      | some r => some r
      | none =>
        match f.stepIn asked with
        | some f' => some (.app f' v)
        | none => (v.stepIn asked).map (.app f)
  | .fn b => (b.stepIn asked).map .fn
  | .fnPair b => (b.stepIn asked).map .fnPair
  | .fnOf a b => (b.stepIn asked).map (.fnOf a)
  | .block f g =>
      match f.stepIn asked with
      | some f' => some (.block f' g)
      | none => (g.stepIn asked).map (.block f)
  | .pair u v =>
      match Raw.wrapped u v with
      | some p => some p
      | none =>
        match u.stepIn asked with
        | some u' => some (.pair u' v)
        | none => (v.stepIn asked).map (.pair u)
  | _ => none

def Raw.step (t : Raw) : Option Raw := t.stepIn false

def Raw.run : Nat → Raw → Raw
  | 0, t => t
  | n + 1, t =>
      match t.step with
      | some t' => Raw.run n t'
      | none => t

def Raw.runFinished : Nat → Raw → Option Raw
  | 0, t => if t.step.isNone then some t else none
  | n + 1, t =>
      match t.step with
      | some t' => Raw.runFinished n t'
      | none => some t

def Raw.answer : Raw → Raw → Option Raw
  | .app .second (.pair .input k), v => if Atom.int.fits v then some (.app k v) else none
  | _, _ => none

end Core
