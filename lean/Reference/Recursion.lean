import Reference.Calculus

namespace Core

inductive Pos where
  | whole
  | first
  | second
  deriving DecidableEq, Repr

inductive Slot where
  | free
  | arg : Pos → Slot
  | part : Pos → Slot
  deriving DecidableEq, Repr

def Slot.pos? : Slot → Option Pos
  | .free => none
  | .arg p => some p
  | .part p => some p

def Slot.ofArm : Option Pos → Slot
  | some p => .part p
  | none => .free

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

def Raw.isPartOf (env : List Slot) (p : Pos) : Raw → Bool
  | .name i => env.getD i .free == .part p
  | _ => false

def Raw.smallerAt (env : List Slot) : Raw → List Pos
  | .pair u v =>
    (if u.isPartOf env .first then [.first] else []) ++
      (if v.isPartOf env .second then [.second] else [])
  | t => if t.isPartOf env .whole then [.whole] else []

def Raw.scrutinee (env : List Slot) : Raw → Option Pos
  | .name i => (env.getD i .free).pos?
  | _ => none

def Raw.isWaiting : Raw → Bool
  | .fn _ => true
  | .fnPair _ => true
  | _ => false

def Raw.selfCalls (self : Nat) (env : List Slot) (arm : Option Pos) : Raw → List (List Pos)
  | .name i => if i = self then [[]] else []
  | .fn b => b.selfCalls (self + 1) (Slot.ofArm arm :: env) none
  | .fnPair b => b.selfCalls (self + 2) (Slot.ofArm arm :: Slot.ofArm arm :: env) none
  | .block f g => f.selfCalls self env arm ++ g.selfCalls self env arm
  | .app .second (.pair o k) =>
    if k.isWaiting then o.selfCalls self env none
    else o.selfCalls self env none ++ k.selfCalls self env none
  | .app (.name i) a =>
    (if i = self then [a.smallerAt env] else []) ++ a.selfCalls self env none
  | .app (.block f g) a =>
    f.selfCalls self env (a.scrutinee env) ++ g.selfCalls self env (a.scrutinee env) ++
      a.selfCalls self env none
  | .app f a => f.selfCalls self env none ++ a.selfCalls self env none
  | .pair u v => u.selfCalls self env none ++ v.selfCalls self env none
  | .define v b =>
    v.selfCalls (self + 1) (.free :: env) none ++ b.selfCalls (self + 1) (.free :: env) none
  | .orElse a b => a.selfCalls self env none ++ b.selfCalls self env none
  | _ => []

def Raw.recursion : Raw → List (List Pos)
  | .fn b => b.selfCalls 1 [.arg .whole, .free] none
  | .fnPair b => b.selfCalls 2 [.arg .second, .arg .first, .free] none
  | t => t.selfCalls 0 [.free] (some .whole)

def Raw.onSmallerParts (v : Raw) : Bool :=
  [Pos.whole, .first, .second].any fun p ↦ v.recursion.all (·.contains p)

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
