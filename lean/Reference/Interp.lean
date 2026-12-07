import Reference.Calculus

namespace Core

def Raw.headIsIndex : Raw → Bool
  | .index _ => true
  | .app function _ => function.headIsIndex
  | _ => false

def Raw.misses (label : String) : Raw → Bool
  | .index other => other != label
  | .fn _ => true
  | .empty => true
  | .entry _ _ _ => true
  | _ => false

def Raw.isEntries : Raw → Bool
  | .empty => true
  | .entry _ _ _ => true
  | _ => false

def Raw.isValue : Raw → Bool
  | .app function argument => function.headIsIndex && function.isValue && argument.isValue
  | .define value body => value.isValue && body.isValue
  | _ => true

def Raw.apply : Raw → Raw → Option Raw
  | .fn body, argument => some (body.subst 0 argument)
  | .empty, _ => some .empty
  | .entry label value rest, .index other =>
      if other = label then some value else some (.app rest (.index other))
  | .entry label value rest, .app tag held =>
      if tag.headIsIndex then some (.app (.app (.entry label value rest) tag) held) else none
  | .entry label _ rest, argument =>
      if argument.misses label then some (.app rest argument) else none
  | _, _ => none

def Raw.mentions (c : Nat) : Raw → Bool
  | .name n => n == c
  | .fn b => b.mentions (c + 1)
  | .entry _ value rest => value.mentions c || rest.mentions c
  | .app f v => f.mentions c || v.mentions c
  | .define v b => v.mentions (c + 1) || b.mentions (c + 1)
  | _ => false

def Raw.choosesOn (value argument : Raw) : Bool :=
  argument.headIsIndex &&
    match value with
    | .fn (.app map (.name 0)) => map.isEntries
    | map => map.isEntries

def Raw.unfolds (inFunction : Bool) (v : Raw) : Bool := !inFunction || !v.mentions 0

def Raw.unfoldsOn (inFunction : Bool) (v u : Raw) : Bool :=
  v.isValue && u.isValue && (v.unfolds inFunction || v.choosesOn u)

def Raw.stepIn (inFunction : Bool) : Raw → Option Raw
  | .define v b =>
      if v.isValue then
        if v.unfolds inFunction then some (b.subst 0 (.define v v)) else none
      else
        match v.stepIn inFunction with
        | some v' => some (.define v' b)
        | none => (b.stepIn inFunction).map (.define v)
  | .app (.define v w) u =>
      if v.unfoldsOn inFunction u then
        some (.app (w.subst 0 (.define v v)) u)
      else (u.stepIn inFunction).map (.app (.define v w))
  | .app (.fn b) v =>
      if v.isValue then some (b.subst 0 v)
      else
        match v.stepIn inFunction with
        | some v' => some (.app (.fn b) v')
        | none => (b.stepIn true).map fun b' ↦ .app (.fn b') v
  | .app f v =>
      match (if f.isValue && v.isValue then Raw.apply f v else none) with
      | some r => some r
      | none =>
        match v.stepIn inFunction with
        | some v' => some (.app f v')
        | none => (f.stepIn inFunction).map (.app · v)
  | .fn b => (b.stepIn true).map .fn
  | .entry label value rest =>
      match value.stepIn inFunction with
      | some value' => some (.entry label value' rest)
      | none => (rest.stepIn inFunction).map (.entry label value)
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

end Core
