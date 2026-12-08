namespace Core

inductive Raw where
  | name (index : Nat)
  | filled (label : String) (content : Raw)
  | opened (label : String) (body : Raw)
  | empty
  | merge (left right : Raw)
  | meet (left right : Raw)
  deriving DecidableEq, Repr

def Raw.lift (c : Nat) : Raw → Raw
  | .name n => if n < c then .name n else .name (n + 1)
  | .filled label content => .filled label (content.lift c)
  | .opened label body => .opened label (body.lift (c + 1))
  | .merge left right => .merge (left.lift c) (right.lift c)
  | .meet left right => .meet (left.lift c) (right.lift c)
  | .empty => .empty

def Raw.subst : Raw → Nat → Raw → Raw
  | .name n, j, s => if n = j then s else if n > j then .name (n - 1) else .name n
  | .filled label content, j, s => .filled label (content.subst j s)
  | .opened label body, j, s => .opened label (body.subst (j + 1) (s.lift 0))
  | .merge left right, j, s => .merge (left.subst j s) (right.subst j s)
  | .meet left right, j, s => .meet (left.subst j s) (right.subst j s)
  | .empty, _, _ => .empty

def Raw.selfMeeting (label : String) (body : Raw) : Raw :=
  .meet (.opened label body) (.filled label (.opened label body))

end Core
