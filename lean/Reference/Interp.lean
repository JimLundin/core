import Reference.Calculus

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

def Raw.num : Raw → Option Int
  | .lit n => some n
  | _ => none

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

def Op.eval (o : Op) : Raw → Raw
  | .pair u v =>
      match u.num, v.num with
      | some a, some b => o.ints a b
      | _, _ => .fail
  | _ => .fail

def Raw.apply : Raw → Raw → Option Raw
  | .fn b, v => some (b.subst 0 v)
  | .fnPair b, .pair u v => some ((b.subst 0 (v.lift 0)).subst 0 u)
  | .block f _, .app .first u => some (.app f u)
  | .block _ g, .app .second u => some (.app g u)
  | .op o, v => if v.waits then none else some (o.eval v)
  | .int, .lit n => some (.lit n)
  | .unitMap, .unit => some .unit
  | .first, _ => none
  | .second, _ => none
  | .name _, _ => none
  | .define _ _, _ => none
  | _, v => if v.waits then none else some .fail

abbrev Context : Type := List (List Raw)

def Raw.isCheck : Raw → Bool
  | .int => true
  | .unitMap => true
  | _ => false

def Raw.hasPassed (context : Context) : Raw → Raw → Bool
  | .name n, check => check.isCheck && decide (check ∈ context.getD n [])
  | .lit _, .int => true
  | .unit, .unitMap => true
  | _, _ => false

def Raw.passes (context : Context) : Raw → Raw → Bool
  | .fail, check => check.isCheck
  | .app f _, check => check.isCheck && f == check
  | value, check => value.hasPassed context check

def Raw.checksPassed (context : Context) (argument : Raw) : List Raw :=
  [Raw.int, Raw.unitMap].filter (argument.passes context)

def Raw.mentions (c : Nat) : Raw → Bool
  | .name n => n == c
  | .fn b => b.mentions (c + 1)
  | .fnPair b => b.mentions (c + 2)
  | .block f g => f.mentions c || g.mentions c
  | .app f v => f.mentions c || v.mentions c
  | .pair u v => u.mentions c || v.mentions c
  | .define v b => v.mentions (c + 1) || b.mentions (c + 1)
  | _ => false

def Raw.isChosen : Raw → Bool
  | .app .first _ => true
  | .app .second _ => true
  | _ => false

def Raw.choosesOn : Raw → Raw → Bool
  | .block _ _, argument => argument.isChosen
  | .fn (.app (.block _ _) (.name 0)), argument => argument.isChosen
  | .fnPair (.app (.block _ _) (.name 1)), .pair left _ => left.isChosen
  | .fnPair (.app (.block _ _) (.name 0)), .pair _ right => right.isChosen
  | _, _ => false

def Raw.unfolds (inFunction : Bool) (v : Raw) : Bool := !inFunction || !v.mentions 0

def Raw.unfoldsOn (inFunction : Bool) (v u : Raw) : Bool :=
  v.isValue && u.isValue && (v.unfolds inFunction || v.choosesOn u)

def Raw.stepIn (context : Context) (inFunction : Bool) : Raw → Option Raw
  | .app .fail _ => some .fail
  | .app _ .fail => some .fail
  | .pair .fail _ => some .fail
  | .pair _ .fail => some .fail
  | .define v b =>
      if v.isValue then
        if v.unfolds inFunction then some (b.subst 0 (.define v v)) else none
      else
        match v.stepIn ([] :: context) inFunction with
        | some v' => some (.define v' b)
        | none => (b.stepIn ([] :: context) inFunction).map (.define v)
  | .app (.define v w) u =>
      if v.unfoldsOn inFunction u then
        some (.app (w.subst 0 (.define v v)) u)
      else (u.stepIn context inFunction).map (.app (.define v w))
  | .app (.fn b) v =>
      if v.isValue then some (b.subst 0 v)
      else
        match v.stepIn context inFunction with
        | some v' => some (.app (.fn b) v')
        | none =>
          (b.stepIn (v.checksPassed context :: context) true).map fun b' ↦ .app (.fn b') v
  | .app f v =>
      match (if f.isValue && v.isValue then Raw.apply f v else none) with
      | some r => some r
      | none =>
        if v.hasPassed context f then some v
        else
          match v.stepIn context inFunction with
          | some v' => some (.app f v')
          | none => (f.stepIn context inFunction).map (.app · v)
  | .fn b => (b.stepIn ([] :: context) true).map .fn
  | .fnPair b => (b.stepIn ([] :: [] :: context) true).map .fnPair
  | .block f g =>
      match f.stepIn context inFunction with
      | some f' => some (.block f' g)
      | none => (g.stepIn context inFunction).map (.block f)
  | .pair u v =>
      match u.stepIn context inFunction with
      | some u' => some (.pair u' v)
      | none => (v.stepIn context inFunction).map (.pair u)
  | _ => none

def Raw.step (t : Raw) : Option Raw := t.stepIn [] false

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

end Core
