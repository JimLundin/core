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

def Raw.ofBytes (bs : List Nat) : Raw :=
  bs.foldr (fun (b : Nat) acc ↦ .app .second (.pair (.lit b) acc)) (.app .first .unit)

def Raw.bytes : Raw → Option (List Nat)
  | .app .first .unit => some []
  | .app .second (.pair (.lit b) rest) =>
      if 0 ≤ b ∧ b < 256 then rest.bytes.map (b.toNat :: ·) else none
  | _ => none

def utf8 (t : String) : List Nat := t.toUTF8.toList.map UInt8.toNat

structure World where
  inputs : List Int
  files : List (String × List Nat)
  printed : List (List Nat)
  deriving DecidableEq, Repr

def World.file (w : World) (p : String) : Option (List Nat) :=
  (w.files.find? (·.1 == p)).map (·.2)

def World.put (w : World) (p : String) (t : List Nat) : World :=
  { w with files := (p, t) :: w.files.filter (·.1 != p) }

def World.answer (w : World) : Raw → Raw → Option (Raw × World)
  | .app .first type, k =>
      match w.inputs with
      | i :: is => some (.app k (.app type (.lit i)), { w with inputs := is })
      | [] => none
  | .app .second (.app .first line), k =>
      match line.bytes with
      | some s => some (.app k .unit, { w with printed := w.printed ++ [s] })
      | none => some (.fail, w)
  | .app .second (.app .second (.app .first path)), k =>
      match path.text.bind w.file with
      | some t => some (.app k (Raw.ofBytes t), w)
      | none => some (.fail, w)
  | .app .second (.app .second (.app .second (.pair path text))), k =>
      match path.text, text.bytes with
      | some p, some t => some (.app k .unit, w.put p t)
      | _, _ => some (.fail, w)
  | _, _ => none

def Raw.answer : Raw → Raw → Option Raw
  | .app .second (.pair (.app .first type) k), v => some (.app k (.app type v))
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
