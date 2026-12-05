import Reference.Interp

namespace Core

def Raw.ofText (t : String) : Raw :=
  t.toList.foldr (fun c acc ↦ .app .second (.pair (.lit c.toNat) acc)) (.app .first .unit)

def Raw.text : Raw → Option String
  | .app .first .unit => some ""
  | .app .second (.pair (.lit c) rest) =>
      if (Char.ofNat c.toNat).toNat = c then rest.text.map (Char.ofNat c.toNat).toString.append
      else none
  | _ => none

structure World where
  inputs : List Int
  files : List (String × String)
  printed : List String
  deriving DecidableEq, Repr

def World.file (w : World) (p : String) : Option String :=
  (w.files.find? (·.1 == p)).map (·.2)

def World.put (w : World) (p t : String) : World :=
  { w with files := (p, t) :: w.files.filter (·.1 != p) }

def World.answer (w : World) : Raw → Raw → Option (Raw × World)
  | .input, k =>
      match w.inputs with
      | i :: is => some (.app k (.lit i), { w with inputs := is })
      | [] => none
  | .pair (.host .print) line, k =>
      match line.text with
      | some s => some (.app k .unit, { w with printed := w.printed ++ [s] })
      | none => some (.fail, w)
  | .pair (.host .read) path, k =>
      match path.text.bind w.file with
      | some t => some (.app k (Raw.ofText t), w)
      | none => some (.fail, w)
  | .pair (.host .write) (.pair path text), k =>
      match path.text, text.text with
      | some p, some t => some (.app k .unit, w.put p t)
      | _, _ => some (.fail, w)
  | .pair (.host .write) _, _ => some (.fail, w)
  | _, _ => none

def Raw.serve (fuel : Nat) : Nat → World → Raw → Option (Raw × World)
  | 0, _, _ => none
  | n + 1, w, t =>
      match t.runFinished fuel with
      | none => none
      | some (.app .second (.pair o k)) =>
          match w.answer o k with
          | some (t', w') => Raw.serve fuel n w' t'
          | none => some (.app .second (.pair o k), w)
      | some r => some (r, w)

end Core
