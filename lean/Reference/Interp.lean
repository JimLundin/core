import Reference.Calculus

namespace Core

def Raw.waits : Raw → Bool
  | .filled _ _ => true
  | .app function _ => function.waits
  | _ => false

def Raw.isValue : Raw → Bool
  | .filled _ content => content.isValue
  | .merge left right => left.isValue && right.isValue
  | .app function argument => function.waits && function.isValue && argument.isValue
  | .define value body => value.isValue && body.isValue
  | _ => true

def Raw.apply : Raw → Raw → Option Raw
  | .opened label body, .filled other content =>
      if other = label then some (body.subst 0 content) else some .empty
  | .opened _ _, .opened _ _ => some .empty
  | .opened label body, .merge first second =>
      some (.merge (.app (.opened label body) first) (.app (.opened label body) second))
  | .opened _ _, .empty => some .empty
  | .merge first second, argument =>
      some (.merge (.app first argument) (.app second argument))
  | .empty, _ => some .empty
  | _, _ => none

def Raw.mentions (c : Nat) : Raw → Bool
  | .name n => n == c
  | .filled _ content => content.mentions c
  | .opened _ body => body.mentions (c + 1)
  | .merge left right => left.mentions c || right.mentions c
  | .app f v => f.mentions c || v.mentions c
  | .define v b => v.mentions (c + 1) || b.mentions (c + 1)
  | .empty => false

def Raw.isArms : Raw → Bool
  | .opened _ _ => true
  | .merge left right => left.isArms && right.isArms
  | _ => false

def Raw.isEntries : Raw → Bool
  | .filled _ _ => true
  | .merge left right => left.isEntries && right.isEntries
  | _ => false

def Raw.choosesOn (value argument : Raw) : Bool := value.isArms && argument.isEntries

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
      else
        match u.stepIn inFunction with
        | some u' => some (.app (.define v w) u')
        | none =>
          if v.isValue then none
          else (v.stepIn inFunction).map fun v' ↦ .app (.define v' w) u
  | .app (.opened label body) argument =>
      match (if argument.isValue then Raw.apply (.opened label body) argument else none) with
      | some r => some r
      | none =>
        match argument.stepIn inFunction with
        | some argument' => some (.app (.opened label body) argument')
        | none => (body.stepIn true).map fun body' ↦ .app (.opened label body') argument
  | .app f v =>
      match (if f.isValue && v.isValue then Raw.apply f v else none) with
      | some r => some r
      | none =>
        match v.stepIn inFunction with
        | some v' => some (.app f v')
        | none => (f.stepIn inFunction).map (.app · v)
  | .opened label body => (body.stepIn true).map (.opened label)
  | .filled label content => (content.stepIn inFunction).map (.filled label)
  | .merge left .empty => some left
  | .merge .empty right => some right
  | .merge left right =>
      match left.stepIn inFunction with
      | some left' => some (.merge left' right)
      | none => (right.stepIn inFunction).map (.merge left)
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
