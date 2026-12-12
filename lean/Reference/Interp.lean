import Reference.Calculus

namespace Core

def Raw.isNamed : Raw → Bool
  | .opened _ _ => true
  | .filled _ _ => true
  | _ => false

def Raw.isNames : Raw → Bool
  | .opened _ _ => true
  | .filled _ _ => true
  | .one => true
  | .product left right => left.isNames && right.isNames
  | _ => false

def Raw.contracted (inOpened : Bool) : Raw → Raw → Option Raw
  | .opened label body, .filled other content =>
      if other = label then
        if inOpened && content.uses 0 then none else some (body.subst 0 (Raw.held other content))
      else some .one
  | .filled other content, .opened label body =>
      if other = label then
        if inOpened && content.uses 0 then none else some (body.subst 0 (Raw.held other content))
      else some .one
  | .opened _ _, .opened _ _ => some .one
  | .filled _ _, .filled _ _ => some .one
  | _, _ => none

def Raw.fire (inOpened : Bool) : Raw → Raw → Option Raw
  | .zero, _ => some .zero
  | _, .zero => some .zero
  | .sum first second, right => some (.sum (.meet first right) (.meet second right))
  | left, .sum first second => some (.sum (.meet left first) (.meet left second))
  | .one, right => if right.isNames then some .one else none
  | left, .one => if left.isNames then some .one else none
  | .product first second, right =>
      if right.isNames then some (.product (.meet first right) (.meet second right))
      else
        match right with
        | .product third fourth =>
            if (Raw.product first second).isNames then
              some (.product (.meet (.product first second) third)
                (.meet (.product first second) fourth))
            else none
        | _ => none
  | left, .product first second =>
      if left.isNames then some (.product (.meet left first) (.meet left second)) else none
  | left, right => Raw.contracted inOpened left right

def Raw.gathered : Raw → Raw → Option Raw
  | .zero, _ => some .zero
  | _, .zero => some .zero
  | .one, right => some right
  | left, .one => some left
  | .sum first second, right => some (.sum (.product first right) (.product second right))
  | left, .sum first second => some (.sum (.product left first) (.product left second))
  | _, _ => none

def Raw.stepIn (inOpened : Bool) : Raw → Option Raw
  | .meet left right =>
      match right.stepIn inOpened with
      | some right' => some (.meet left right')
      | none =>
        match left.stepIn inOpened with
        | some left' => some (.meet left' right)
        | none => Raw.fire inOpened left right
  | .opened label body => (body.stepIn true).map (.opened label)
  | .filled label content => (content.stepIn inOpened).map (.filled label)
  | .sum left right =>
      match left.stepIn inOpened with
      | some left' => some (.sum left' right)
      | none =>
        match right.stepIn inOpened with
        | some right' => some (.sum left right')
        | none =>
          match left, right with
          | .zero, right => some right
          | left, .zero => some left
          | _, _ => none
  | .product left right =>
      match left.stepIn inOpened with
      | some left' => some (.product left' right)
      | none =>
        match right.stepIn inOpened with
        | some right' => some (.product left right')
        | none => Raw.gathered left right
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
