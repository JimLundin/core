import Reference.Interp

namespace Core

def Raw.runBody (fuel : Nat) : Raw → Option Raw
  | .fn b => (b.runFinished fuel).map .fn
  | .fnPair b => (b.runFinished fuel).map .fnPair
  | .block f g =>
    match f.runBody fuel, g.runBody fuel with
    | some f', some g' => some (.block f' g')
    | _, _ => none
  | t => t.runFinished fuel

def Raw.asksAfterRunning (v : Raw) : Bool :=
  match v.runBody 10000 with
  | some r => r.asksBetween
  | none => false

def Raw.wellFounded : Raw → Bool
  | .define v b =>
    (!v.mentions 0 || v.asksBetween || v.asksAfterRunning) && v.wellFounded && b.wellFounded
  | .fn b => b.wellFounded
  | .fnPair b => b.wellFounded
  | .block f g => f.wellFounded && g.wellFounded
  | .app f v => f.wellFounded && v.wellFounded
  | .pair u v => u.wellFounded && v.wellFounded
  | _ => true

end Core
