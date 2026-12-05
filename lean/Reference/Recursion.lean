import Reference.Calculus

namespace Core

inductive Side where
  | first
  | second
  deriving DecidableEq, Repr

abbrev Place := List Side

inductive Bound where
  | fixed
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

def Call.bare : Call := { measures := [], keeps := fun _ ↦ false }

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

def Slot.within (lo hi : Option Bound) : Slot → Slot
  | .arg p => .bounded p lo hi
  | .bounded p lo' hi' => .bounded p (lo.or lo') (hi.or hi')
  | _ => .free

def Slot.none3 : Slot × Slot × Slot := (.free, .free, .free)

def Measure.places : Measure → List Place
  | .parts p => [p]
  | .down p q => p :: q.toList
  | .up p q => p :: q.toList

def Op.bounds : Op → Option (Bool × Bool)
  | .greater => some (true, false)
  | .atLeast => some (true, false)
  | .less => some (false, true)
  | .atMost => some (false, true)
  | .equal => some (true, true)
  | _ => none

def Raw.mentions (c : Nat) : Raw → Bool
  | .name n => n == c
  | .fn b => b.mentions (c + 1)
  | .fnPair b => b.mentions (c + 2)
  | .block f g => f.mentions c || g.mentions c
  | .app f v => f.mentions c || v.mentions c
  | .pair u v => u.mentions c || v.mentions c
  | .define v b => v.mentions (c + 1) || b.mentions (c + 1)
  | .orElse a b => a.mentions c || b.mentions c
  | _ => false

def Raw.uses (lo hi : Nat) : Raw → Bool
  | .name n => lo ≤ n && n ≤ hi
  | .fn b => b.uses (lo + 1) (hi + 1)
  | .fnPair b => b.uses (lo + 2) (hi + 2)
  | .block f g => f.uses lo hi || g.uses lo hi
  | .app f v => f.uses lo hi || v.uses lo hi
  | .pair u v => u.uses lo hi || v.uses lo hi
  | .define v b => v.uses (lo + 1) (hi + 1) || b.uses (lo + 1) (hi + 1)
  | .orElse a b => a.uses lo hi || b.uses lo hi
  | _ => false

def Raw.boundBy (self : Nat) (y : Raw) (s : Slot) : Option Bound :=
  if y.uses 0 self then s.place?.map .place else some .fixed

def Raw.slots (self : Nat) (env : List Slot) : Raw → Slot × Slot × Slot
  | .name i =>
    let s := env.getD i .free
    (s, s.split)
  | .pair u v => (.free, (u.slots self env).1, (v.slots self env).1)
  | .app (.op o) (.pair l r) =>
    match o.bounds with
    | some (low, high) =>
      let sl := (l.slots self env).1
      let sr := (r.slots self env).1
      let bl := l.boundBy self sl
      let br := r.boundBy self sr
      (.free, sl.within (if low then br else none) (if high then br else none),
        sr.within (if high then bl else none) (if low then bl else none))
    | none => Slot.none3
  | .app .int t => t.slots self env
  | .app (.fn b) c => b.slots (self + 1) ((c.slots self env).1 :: env)
  | .app (.fnPair b) c =>
    let s := c.slots self env
    b.slots (self + 2) (s.2.2 :: s.2.1 :: env)
  | _ => Slot.none3

def Raw.keeps (self : Nat) (env : List Slot) (here : Place) : Place → Raw → Bool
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
  | some (.place q) => if keep q then [make (some q)] else []
  | none => []

def Raw.measuresAt (self : Nat) (env : List Slot) (keep : Place → Bool) (p : Place) (t : Raw) :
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
  parts ++ steps

def Raw.call (self : Nat) (env : List Slot) (a : Raw) : Call :=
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

def Raw.selfCalls (self : Nat) (env : List Slot) (bind : Slot × Slot × Slot) : Raw → List Call
  | .name i => if i = self then [Call.bare] else []
  | .fn b => b.selfCalls (self + 1) (bind.1 :: env) Slot.none3
  | .fnPair b => b.selfCalls (self + 2) (bind.2.2 :: bind.2.1 :: env) Slot.none3
  | .block f g => f.selfCalls self env bind ++ g.selfCalls self env bind
  | .app .second (.pair o k) =>
    if k.isWaiting then o.selfCalls self env Slot.none3
    else o.selfCalls self env Slot.none3 ++ k.selfCalls self env Slot.none3
  | .app (.name i) a =>
    (if i = self then [a.call self env] else []) ++ a.selfCalls self env Slot.none3
  | .app (.block f g) a =>
    let s := (a.slots self env).1.below
    f.selfCalls self env (s, s, s) ++ g.selfCalls self env (s, s, s) ++
      a.selfCalls self env Slot.none3
  | .app f a => f.selfCalls self env (a.slots self env) ++ a.selfCalls self env Slot.none3
  | .pair u v => u.selfCalls self env Slot.none3 ++ v.selfCalls self env Slot.none3
  | .define v b =>
    let s := if v.mentions 0 then Slot.free else (v.slots (self + 1) (.free :: env)).1
    v.selfCalls (self + 1) (.free :: env) Slot.none3 ++
      b.selfCalls (self + 1) (s :: env) Slot.none3
  | .orElse a b => a.selfCalls self env Slot.none3 ++ b.selfCalls self env Slot.none3
  | _ => []

def Raw.recursion : Raw → List Call
  | .fn b => b.selfCalls 1 [.arg [], .free] Slot.none3
  | .fnPair b => b.selfCalls 2 [.arg [.second], .arg [.first], .free] Slot.none3
  | t => t.selfCalls 0 [.free] (.part [], .part [], .part [])

def Measure.settles (m : Measure) (c : Call) : Bool :=
  c.measures.contains m || m.places.all c.keeps

def ordered (ms : List Measure) : Nat → List Call → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, cs =>
    ms.any fun m ↦
      cs.all m.settles && cs.any (·.measures.contains m) &&
        ordered ms n (cs.filter fun c ↦ !c.measures.contains m)

def Raw.onSmallerParts (v : Raw) : Bool :=
  let cs := v.recursion
  ordered (cs.flatMap (·.measures)) cs.length cs

def Raw.wellFounded : Raw → Bool
  | .define v b => (!v.mentions 0 || v.onSmallerParts) && v.wellFounded && b.wellFounded
  | .fn b => b.wellFounded
  | .fnPair b => b.wellFounded
  | .block f g => f.wellFounded && g.wellFounded
  | .app f v => f.wellFounded && v.wellFounded
  | .pair u v => u.wellFounded && v.wellFounded
  | .orElse a b => a.wellFounded && b.wellFounded
  | _ => true

end Core
