import Reference.Interp

namespace Core

def Raw.asksAfterRunning (v : Raw) : Bool :=
  match v.runFinished 10000 with
  | some r => r.asksBetween
  | none => false

def Raw.wellFounded : Raw → Bool
  | .define v b =>
    (!v.mentions 0 || v.asksBetween || v.asksAfterRunning) && v.wellFounded && b.wellFounded
  | .fn b => b.wellFounded
  | .fnPair b => b.wellFounded
  | .fnOf _ b => b.wellFounded
  | .block f g => f.wellFounded && g.wellFounded
  | .app f v => f.wellFounded && v.wellFounded
  | .pair u v => u.wellFounded && v.wellFounded
  | _ => true

end Core
