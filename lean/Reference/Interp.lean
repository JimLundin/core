import Reference.Calculus

namespace Core

def Raw.mentions (c : Nat) : Raw → Bool
  | .name n => n == c
  | .filled _ content => content.mentions (c + 1)
  | .opened _ body => body.mentions (c + 1)
  | .merge left right => left.mentions c || right.mentions c
  | .meet left right => left.mentions c || right.mentions c
  | .empty => false

def Raw.refersToItself (content : Raw) : Bool := content.mentions 0

def Raw.isValue : Raw → Bool
  | .filled _ content => content.isValue
  | .merge left right => left.isValue && right.isValue
  | .meet (.opened label _) (.filled other content) =>
      other == label && content.refersToItself && content.isValue
  | .meet (.filled other content) (.opened label _) =>
      other == label && content.refersToItself && content.isValue
  | .meet _ _ => false
  | _ => true

def Raw.apply : Raw → Raw → Option Raw
  | _, .empty => some .empty
  | .opened label body, .filled other content =>
      if other = label then some (body.subst 0 (Raw.unrolled label content)) else some .empty
  | .filled other content, .opened label body =>
      if other = label then some (body.subst 0 (Raw.unrolled label content)) else some .empty
  | .opened _ _, .opened _ _ => some .empty
  | .filled _ _, .filled _ _ => some .empty
  | .opened label body, .merge first second =>
      some (.merge (.meet (.opened label body) first) (.meet (.opened label body) second))
  | .filled label content, .merge first second =>
      some (.merge (.meet (.filled label content) first) (.meet (.filled label content) second))
  | .merge first second, argument =>
      some (.merge (.meet first argument) (.meet second argument))
  | .empty, _ => some .empty
  | _, _ => none

def Raw.isArms : Raw → Bool
  | .opened _ _ => true
  | .merge left right => left.isArms && right.isArms
  | _ => false

def Raw.isChoice : Raw → Bool
  | .merge left right => left.isArms && right.isArms
  | _ => false

def Raw.isEntries : Raw → Bool
  | .filled _ _ => true
  | .merge left right => left.isEntries && right.isEntries
  | _ => false

def Raw.choosesOn (content argument : Raw) : Bool := content.isChoice && argument.isEntries

def Raw.unrolls (inFunction : Bool) (content : Raw) : Bool :=
  !inFunction || !content.refersToItself

def Raw.fire (inFunction : Bool) (left right : Raw) : Option Raw :=
  if left.isValue && right.isValue then
    match left, right with
    | .meet (.opened label body) (.filled other content), argument =>
        if other == label && content.choosesOn argument then
          some (.meet (body.subst 0 (Raw.unrolled label content)) argument)
        else Raw.apply left right
    | .meet (.filled other content) (.opened label body), argument =>
        if other == label && content.choosesOn argument then
          some (.meet (body.subst 0 (Raw.unrolled label content)) argument)
        else Raw.apply left right
    | .opened label _, .filled other content =>
        if other == label && !content.unrolls inFunction then none else Raw.apply left right
    | .filled other content, .opened label _ =>
        if other == label && !content.unrolls inFunction then none else Raw.apply left right
    | _, _ => Raw.apply left right
  else none

def Raw.stepIn (inFunction : Bool) : Raw → Option Raw
  | .meet left right =>
      match Raw.fire inFunction left right with
      | some result => some result
      | none =>
        match right.stepIn inFunction with
        | some right' => some (.meet left right')
        | none => (left.stepIn inFunction).map (.meet · right)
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
