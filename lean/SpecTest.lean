import Reference.Parse

open Core Core.Parse

def fuel : Nat := 100000

def splitLines (cs : List Char) : List (List Char) :=
  let (cur, acc) := cs.foldl
    (fun (cur, acc) c ↦ if c == '\n' then ([], cur.reverse :: acc) else (c :: cur, acc))
    (([] : List Char), ([] : List (List Char)))
  (cur.reverse :: acc).reverse

def isFence (line : List Char) : Bool := line.take 3 == ['`', '`', '`']

def info (line : List Char) : List Char := (line.drop 3).filter (fun c ↦ !c.isWhitespace)

inductive Mode where
  | outside
  | other
  | collecting (lines : List (List Char))

def blocksFrom (tag : List Char) :
    List (List Char) → Mode → List (List (List Char)) → List (List (List Char))
  | [], _, acc => acc.reverse
  | l :: ls, .outside, acc =>
    if isFence l then
      if info l == tag then blocksFrom tag ls (.collecting []) acc
      else blocksFrom tag ls .other acc
    else blocksFrom tag ls .outside acc
  | l :: ls, .other, acc =>
    if isFence l then blocksFrom tag ls .outside acc else blocksFrom tag ls .other acc
  | l :: ls, .collecting cur, acc =>
    if isFence l then blocksFrom tag ls .outside (cur.reverse :: acc)
    else blocksFrom tag ls (.collecting (l :: cur)) acc

def blocks (tag : String) (lines : List (List Char)) : List (List (List Char)) :=
  blocksFrom tag.toList lines .outside []

def runTerm (t : Raw) : Except String Raw :=
  match t.runFinished fuel with
  | some r => .ok r
  | none => .error s!"did not finish in {fuel} steps"

def splitArrow (toks : Array Tok) : Option (Array Tok × Array Tok) :=
  match toks.findIdx? (· == Tok.sym "⇒") with
  | some i => some (toks.extract 0 i, toks.extract (i + 1) toks.size)
  | none => none

def expected (globals : List (String × Raw)) (toks : Array Tok) : Except String Raw :=
  if toks == #[Tok.ident "fails"] then .ok .fail
  else term globals [] toks >>= checked >>= runTerm

def checkLine (globals : List (String × Raw)) (prev : Option Raw) (toks : Array Tok) :
    Except String (Option Raw) := do
  let some (lhs, rhs) := splitArrow toks | throw "a check is written: term ⇒ result"
  if rhs == #[Tok.ident "refused"] then
    match checked (← term globals [] lhs) with
    | .ok _ => throw "accepted, expected refused"
    | .error _ => return none
  let want ← expected globals rhs
  match lhs[0]?, lhs[1]?, lhs[2]? with
  | some (Tok.ident "then"), some (Tok.ident "input"), some (Tok.sym "=") =>
    let some residual := prev | throw "a then line needs a check above it"
    let v ← term globals [] (lhs.extract 3 lhs.size)
    if !Atom.fits .int v then throw s!"the input is an Int, and {repr v} is not one"
    let some answered := residual.answer v | throw "the line above does not ask for an input"
    let actual ← runTerm answered
    if actual == want then return prev
    else throw s!"runs to {repr actual}, expected {repr want}"
  | _, _, _ =>
    let actual ← runTerm (← checked (← term globals [] lhs))
    if actual == want then return some actual
    else throw s!"runs to {repr actual}, expected {repr want}"

def loadDefs (bs : List (List (List Char))) : Except String (List (String × Raw)) := do
  let mut globals : List (String × Raw) := []
  for b in bs do
    for line in b do
      let toks ← lex line
      if toks.isEmpty then continue
      match definition globals toks with
      | .ok d => globals := d :: globals
      | .error e => throw s!"{e}: {chars line}"
  return globals

def readSpec (args : List String) : IO String := do
  match args with
  | path :: _ => IO.FS.readFile path
  | [] =>
    if (← System.FilePath.pathExists "../spec/core.md") then IO.FS.readFile "../spec/core.md"
    else IO.FS.readFile "spec/core.md"

def main (args : List String) : IO UInt32 := do
  let lines := splitLines (← readSpec args).toList
  let globals ← match loadDefs (blocks "core-defs" lines) with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"definition: {e}")
  let mut passed := 0
  let mut failed := 0
  for b in blocks "core-runs" lines do
    let mut prev : Option Raw := none
    for line in b do
      match lex line with
      | .error e =>
        IO.eprintln s!"FAIL {chars line}\n  {e}"
        failed := failed + 1
      | .ok toks =>
        if toks.isEmpty then continue
        match checkLine globals prev toks with
        | .ok p =>
          prev := p
          passed := passed + 1
        | .error e =>
          IO.eprintln s!"FAIL {chars line}\n  {e}"
          failed := failed + 1
  IO.println s!"{globals.length} definitions, {passed} checks passed, {failed} failed"
  return if failed == 0 && passed > 0 then 0 else 1
