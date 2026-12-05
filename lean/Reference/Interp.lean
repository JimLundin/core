import Reference.Calculus

namespace Core

def Raw.isValue : Raw → Bool
  | .pair u v => u.isValue && v.isValue
  | .app .first v => v.isValue
  | .app .second v => v.isValue
  | .app _ _ => false
  | .define v b => v.isValue && b.isValue
  | .fail => false
  | .orElse _ _ => false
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
  | text : String → Val
  | input : Val
  | other : Val
  deriving DecidableEq, Repr

def Val.intLike : Val → Bool
  | .int _ => true
  | .input => true
  | _ => false

inductive View where
  | one : Val → View
  | two : Val → Val → View
  deriving DecidableEq, Repr

def Raw.val : Raw → Val
  | .lit n => .int n
  | .str s => .text s
  | .input _ _ => .input
  | _ => .other

def Raw.view : Raw → View
  | .pair u v => .two u.val v.val
  | t => .one t.val

def Op.onInts : Op → Bool
  | .textAdd => false
  | .textLength => false
  | .textFirst => false
  | _ => true

def Op.ints : Op → Int → Int → Raw
  | .intAdd, a, b => .lit (a + b)
  | .intSub, a, b => .lit (a - b)
  | .intMul, a, b => .lit (a * b)
  | .less, a, b => if a < b then .pair (.lit a) (.lit b) else .fail
  | .greater, a, b => if a > b then .pair (.lit a) (.lit b) else .fail
  | .atMost, a, b => if a ≤ b then .pair (.lit a) (.lit b) else .fail
  | .atLeast, a, b => if a ≥ b then .pair (.lit a) (.lit b) else .fail
  | .equal, a, b => if a = b then .pair (.lit a) (.lit b) else .fail
  | .differ, a, b => if a = b then .fail else .pair (.lit a) (.lit b)
  | _, _, _ => .fail

def Op.texts : Op → String → String → Raw
  | .equal, a, b => if a = b then .pair (.str a) (.str b) else .fail
  | .differ, a, b => if a = b then .fail else .pair (.str a) (.str b)
  | .textAdd, a, b => .str (a ++ b)
  | _, _, _ => .fail

def Op.text : Op → String → Raw
  | .textLength, s => .lit s.length
  | .textFirst, s =>
      match s.toList with
      | [] => .fail
      | c :: _ => .str (String.singleton c)
  | _, _ => .fail

def Op.eval : Op → View → Option Raw
  | o, .two (.int a) (.int b) => some (o.ints a b)
  | o, .two (.text a) (.text b) => some (o.texts a b)
  | o, .two a b => if o.onInts && a.intLike && b.intLike then none else some .fail
  | o, .one (.text s) => some (o.text s)
  | _, .one _ => some .fail

def Raw.shapeKnown : Raw → Bool
  | .name _ => false
  | _ => true

def Raw.apply : Raw → Raw → Option Raw
  | .fn b, v => some (b.subst 0 v)
  | .fnPair b, .pair u v => some ((b.subst 0 (v.lift 0)).subst 0 u)
  | .block f _, .app .first u => some (.app f u)
  | .block _ g, .app .second u => some (.app g u)
  | .op o, v => if v.waits then none else o.eval v.view
  | .int, .lit n => some (.lit n)
  | .int, .input .int i => some (.input .int i)
  | .text, .str s => some (.str s)
  | .unitMap, .unit => some .unit
  | .first, _ => none
  | .second, _ => none
  | .name _, _ => none
  | .define _ _, _ => none
  | _, v => if v.waits then none else some .fail

def Raw.step : Raw → Option Raw
  | .app .fail _ => some .fail
  | .app _ .fail => some .fail
  | .pair .fail _ => some .fail
  | .pair _ .fail => some .fail
  | .orElse .fail b => some b
  | .orElse a b => if a.isValue then some a else a.step.map (fun a' => .orElse a' b)
  | .define v b =>
      if v.isValue then some (b.subst 0 (.define v v))
      else
        match v.step with
        | some v' => some (.define v' b)
        | none => b.step.map (.define v)
  | .app (.define v w) u =>
      if v.isValue && u.isValue && u.shapeKnown then some (.app (w.subst 0 (.define v v)) u)
      else u.step.map (.app (.define v w))
  | .app f v =>
      match (if f.isValue && v.isValue then Raw.apply f v else none) with
      | some r => some r
      | none =>
        match f.step with
        | some f' => some (.app f' v)
        | none => v.step.map (.app f)
  | .fn b => b.step.map .fn
  | .fnPair b => b.step.map .fnPair
  | .block f g =>
      match f.step with
      | some f' => some (.block f' g)
      | none => g.step.map (.block f)
  | .pair u v =>
      match u.step with
      | some u' => some (.pair u' v)
      | none => v.step.map (.pair u)
  | _ => none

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

def Raw.supply (t : Raw) (input : Raw) : Raw := t.fill 0 input

end Core
