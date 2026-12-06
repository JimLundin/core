import Reference.Interp

namespace Core

def Raw.runApplied : Nat → Raw → Option Raw
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .fn b => ((b.runFinished 10000).bind (Raw.runApplied fuel)).map .fn
    | .fnPair b => ((b.runFinished 10000).bind (Raw.runApplied fuel)).map .fnPair
    | .block f g =>
      match f.runApplied fuel, g.runApplied fuel with
      | some f', some g' => some (.block f' g')
      | _, _ => none
    | .app .second (.pair o k) =>
      if k.isWaiting then (o.runApplied fuel).map fun o' ↦ .app .second (.pair o' k)
      else
        match o.runApplied fuel, k.runApplied fuel with
        | some o', some k' => some (.app .second (.pair o' k'))
        | _, _ => none
    | .app f v =>
      match f.runApplied fuel, v.runApplied fuel with
      | some f', some v' => some (.app f' v')
      | _, _ => none
    | .pair u v =>
      match u.runApplied fuel, v.runApplied fuel with
      | some u', some v' => some (.pair u' v')
      | _, _ => none
    | t => some t

def Raw.asksAfterRunning (v : Raw) : Bool :=
  match (v.runFinished 10000).bind (Raw.runApplied 10000) with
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
