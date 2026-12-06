import Reference.Calculus

namespace Core

inductive Side where
  | first
  | second
  deriving DecidableEq, Repr

abbrev Place := List Side

inductive Bound where
  | fixed
  | lit : Int → Bound
  | place : Place → Bound
  deriving DecidableEq, Repr

inductive Slot where
  | free
  | arg : Place → Slot
  | part : Place → Slot
  | bounded : Place → Option Bound → Option Bound → Slot
  deriving DecidableEq, Repr

inductive Measure where
  | parts : Place → Measure
  | down : Place → Option Place → Measure
  | up : Place → Option Place → Measure
  deriving DecidableEq, Repr

structure Call where
  measures : List Measure
  keeps : Place → Bool
  asked : Bool := false

def Call.bare : Call := { measures := [], keeps := fun _ ↦ false }

def Call.behindRequest (c : Call) : Call := { c with asked := true }

def Slot.place? : Slot → Option Place
  | .arg p => some p
  | .bounded p _ _ => some p
  | _ => none

def Slot.split : Slot → Slot × Slot
  | .arg p => (.arg (p ++ [.first]), .arg (p ++ [.second]))
  | .part p => (.part p, .part p)
  | _ => (.free, .free)

def Slot.below : Slot → Slot
  | .arg p => .part p
  | .part p => .part p
  | .bounded p _ _ => .part p
  | .free => .free

def Slot.none3 : Slot × Slot × Slot := (.free, .free, .free)

def Slot.within (lo hi : Option Bound) : Slot → Slot
  | .arg p => .bounded p lo hi
  | .bounded p lo' hi' => .bounded p (lo.or lo') (hi.or hi')
  | _ => .free


def Measure.places : Measure → List Place
  | .parts p => [p]
  | .down p q => p :: q.toList
  | .up p q => p :: q.toList

abbrev Info := Slot × Slot × Slot

def Slot.info (s : Slot) : Info := (s, s.split)

def Op.bounds : Op → Bool → Option (Bool × Bool)
  | .greater, true => some (true, false)
  | .greater, false => some (false, true)
  | .atLeast, true => some (true, false)
  | .atLeast, false => some (false, true)
  | .less, true => some (false, true)
  | .less, false => some (true, false)
  | .atMost, true => some (false, true)
  | .atMost, false => some (true, false)
  | .equal, true => some (true, true)
  | .differ, false => some (true, true)
  | _, _ => none

def Raw.mentions (c : Nat) : Raw → Bool
  | .name n => n == c
  | .fn b => b.mentions (c + 1)
  | .fnPair b => b.mentions (c + 2)
  | .block f g => f.mentions c || g.mentions c
  | .app f v => f.mentions c || v.mentions c
  | .pair u v => u.mentions c || v.mentions c
  | .define v b => v.mentions (c + 1) || b.mentions (c + 1)
  | _ => false

def Raw.uses (lo hi : Nat) : Raw → Bool
  | .name n => lo ≤ n && n ≤ hi
  | .fn b => b.uses (lo + 1) (hi + 1)
  | .fnPair b => b.uses (lo + 2) (hi + 2)
  | .block f g => f.uses lo hi || g.uses lo hi
  | .app f v => f.uses lo hi || v.uses lo hi
  | .pair u v => u.uses lo hi || v.uses lo hi
  | .define v b => v.uses (lo + 1) (hi + 1) || b.uses (lo + 1) (hi + 1)
  | _ => false

def Raw.boundBy (self : Nat) (y : Raw) (s : Slot) : Option Bound :=
  if y.uses 0 self then s.place?.map .place
  else
    match y with
    | .lit n => some (.lit n)
    | _ => some .fixed

def Raw.compared (self : Nat) (o : Op) (l r : Raw) (sl sr : Slot) (holds : Bool) : Info :=
  match o.bounds holds with
  | some (low, high) =>
    let bl := l.boundBy self sl
    let br := r.boundBy self sr
    (.free, sl.within (if low then br else none) (if high then br else none),
      sr.within (if high then bl else none) (if low then bl else none))
  | none => Slot.none3

def Raw.slots (self : Nat) (env : List Info) : Raw → Info
  | .name i => env.getD i Slot.none3
  | .pair u v => (.free, (u.slots self env).1, (v.slots self env).1)
  | .app .int t => t.slots self env
  | .app (.fn b) c => b.slots (self + 1) (c.slots self env :: env)
  | .app (.fnPair b) c =>
    let s := c.slots self env
    b.slots (self + 2) (s.2.2.info :: s.2.1.info :: env)
  | .app (.block (.fn b) .noArms) (.app (.op o) (.pair l r)) =>
    let s := Raw.compared self o l r (l.slots self env).1 (r.slots self env).1 true
    b.slots (self + 1) (s :: env)
  | .app f _ =>
    match (f.slots self env).1 with
    | .part p => (Slot.part p).info
    | _ => Slot.none3
  | _ => Slot.none3

def Raw.keeps (self : Nat) (env : List Info) (here : Place) : Place → Raw → Bool
  | .first :: r, .pair u v =>
    ((Raw.pair u v).slots self env).1.place? == some here ||
      u.keeps self env (here ++ [.first]) r
  | .second :: r, .pair u v =>
    ((Raw.pair u v).slots self env).1.place? == some here ||
      v.keeps self env (here ++ [.second]) r
  | _, t => (t.slots self env).1.place? == some here

def Raw.places : Raw → List Place
  | .pair u v => [] :: (u.places.map (.first :: ·) ++ v.places.map (.second :: ·))
  | _ => [[]]

def Raw.at : Place → Raw → Option Raw
  | [], t => some t
  | .first :: p, .pair u _ => u.at p
  | .second :: p, .pair _ v => v.at p
  | _, _ => none

def Raw.intStep : Raw → Option (Raw × Bool)
  | .app (.op .intSub) (.pair x (.lit c)) => if c = 0 then none else some (x, c > 0)
  | .app (.op .intAdd) (.pair x (.lit c)) => if c = 0 then none else some (x, c < 0)
  | .app (.op .intAdd) (.pair (.lit c) x) => if c = 0 then none else some (x, c < 0)
  | _ => none

def Bound.measure (keep : Place → Bool) (make : Option Place → Measure) :
    Option Bound → List Measure
  | some .fixed => [make none]
  | some (.lit _) => [make none]
  | some (.place q) => if keep q then [make (some q)] else []
  | none => []

def Raw.measuresAt (self : Nat) (env : List Info) (keep : Place → Bool) (p : Place) (t : Raw) :
    List Measure :=
  let parts :=
    match (t.slots self env).1 with
    | .part q => if p.isPrefixOf q then [Measure.parts p] else []
    | .arg q => if p.isPrefixOf q && p != q then [Measure.parts p] else []
    | _ => []
  let steps :=
    match t.intStep with
    | some (x, down) =>
      match (x.slots self env).1 with
      | .bounded q lo hi =>
        if q != p then []
        else if down then Bound.measure keep (.down p) lo
        else Bound.measure keep (.up p) hi
      | _ => []
    | none => []
  let halves :=
    match t with
    | .app (.op .intDiv) (.pair x (.lit c)) =>
      match (x.slots self env).1 with
      | .bounded q (some (.lit lo)) _ =>
        if q = p && 2 ≤ c && 1 ≤ lo then [Measure.down p none] else []
      | _ => []
    | _ => []
  parts ++ steps ++ halves

def Raw.call (self : Nat) (env : List Info) (a : Raw) : Call :=
  let keep := fun p ↦ a.keeps self env [] p
  { measures := a.places.flatMap fun p ↦
      match a.at p with
      | some t => t.measuresAt self env keep p
      | none => []
    keeps := keep }

def Raw.isWaiting : Raw → Bool
  | .fn _ => true
  | .fnPair _ => true
  | _ => false

def Raw.selfCalls (self : Nat) (env : List Info) (bind : Info) : Raw → List Call
  | .name i => if i = self then [Call.bare] else []
  | .fn b => b.selfCalls (self + 1) (bind :: env) Slot.none3
  | .fnPair b => b.selfCalls (self + 2) (bind.2.2.info :: bind.2.1.info :: env) Slot.none3
  | .block f g => f.selfCalls self env bind ++ g.selfCalls self env bind
  | .app .second (.pair o k) =>
    if k.isWaiting then
      o.selfCalls self env Slot.none3 ++ (k.selfCalls self env Slot.none3).map Call.behindRequest
    else o.selfCalls self env Slot.none3 ++ k.selfCalls self env Slot.none3
  | .app (.name i) a =>
    (if i = self then [a.call self env] else []) ++ a.selfCalls self env Slot.none3
  | .app (.block f g) (.app (.op o) (.pair l r)) =>
    let sl := (l.slots self env).1
    let sr := (r.slots self env).1
    f.selfCalls self env (Raw.compared self o l r sl sr true) ++
      g.selfCalls self env (Raw.compared self o l r sl sr false) ++
      l.selfCalls self env Slot.none3 ++ r.selfCalls self env Slot.none3
  | .app (.block f g) a =>
    let s := (a.slots self env).1.below
    f.selfCalls self env (s, s, s) ++ g.selfCalls self env (s, s, s) ++
      a.selfCalls self env Slot.none3
  | .app f a => f.selfCalls self env (a.slots self env) ++ a.selfCalls self env Slot.none3
  | .pair u v => u.selfCalls self env Slot.none3 ++ v.selfCalls self env Slot.none3
  | .define v b =>
    let s := if v.mentions 0 then Slot.none3 else v.slots (self + 1) (Slot.none3 :: env)
    v.selfCalls (self + 1) (Slot.none3 :: env) Slot.none3 ++
      b.selfCalls (self + 1) (s :: env) Slot.none3
  | _ => []

def Raw.recursion : Raw → List Call
  | .fn b => b.selfCalls 1 [(Slot.arg []).info, Slot.none3] Slot.none3
  | .fnPair b =>
    b.selfCalls 2 [(Slot.arg [.second]).info, (Slot.arg [.first]).info, Slot.none3] Slot.none3
  | t => t.selfCalls 0 [Slot.none3] (.part [], .part [], .part [])

def Measure.settles (m : Measure) (c : Call) : Bool :=
  c.measures.contains m || m.places.all c.keeps

def ordered (ms : List Measure) : Nat → List Call → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, cs =>
    ms.any fun m ↦
      cs.all m.settles && cs.any (·.measures.contains m) &&
        ordered ms n (cs.filter fun c ↦ !c.measures.contains m)

def orderedCalls (cs : List Call) : Bool :=
  ordered (cs.flatMap (·.measures)) cs.length cs

def Raw.onSmallerParts (v : Raw) : Bool :=
  orderedCalls v.recursion

def Raw.asksBetween (v : Raw) : Bool :=
  orderedCalls (v.recursion.filter fun c ↦ !c.asked)

def Raw.descentPlaces (v : Raw) : List Place :=
  v.recursion.flatMap fun c ↦ c.measures.flatMap Measure.places

def Raw.knownAt : Place → Raw → Bool
  | _, .name _ => false
  | .first :: p, .pair u _ => u.knownAt p
  | .second :: p, .pair _ v => v.knownAt p
  | _, _ => true

end Core
