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
    let some answered := residual.answer v | throw "the line above does not ask for an input"
    let actual ← runTerm answered
    if actual == want then return prev
    else throw s!"runs to {repr actual}, expected {repr want}"
  | _, _, _ =>
    let actual ← runTerm (← checked (← term globals [] lhs))
    if actual == want then return some actual
    else throw s!"runs to {repr actual}, expected {repr want}"

def clauseWords : List String := ["input", "file", "prints", "wrote"]

def isClause (toks : Array Tok) : Bool :=
  match toks[0]? with
  | some (Tok.ident w) => clauseWords.contains w
  | _ => false

def textArg (toks : Array Tok) (i : Nat) : Except String String :=
  match toks[i]? with
  | some (Tok.text t) => .ok t
  | _ => .error "expected a text in double quotes"

def fileArg (toks : Array Tok) : Except String (String × String) := do
  let p ← textArg toks 1
  if toks[2]? != some (Tok.sym "=") || toks.size != 4 then throw "write it as: \"path\" = \"text\""
  return (p, ← textArg toks 3)

structure Given where
  world : World
  prints : List String
  wrote : List (String × String)

def given (globals : List (String × Raw)) (g : Given) (toks : Array Tok) : Except String Given :=
  match toks[0]? with
  | some (Tok.ident "input") => do
    match ← runTerm (← term globals [] (toks.extract 1 toks.size)) with
    | .lit n => return { g with world.inputs := g.world.inputs ++ [n] }
    | v => throw s!"the input is an Int, and {repr v} is not one"
  | some (Tok.ident "file") => do
    let (p, t) ← fileArg toks
    return { g with world := g.world.put p (utf8 t) }
  | some (Tok.ident "prints") => do
    if toks.size != 2 then throw "write it as: prints \"line\""
    return { g with prints := g.prints ++ [← textArg toks 1] }
  | some (Tok.ident "wrote") => do
    let f ← fileArg toks
    return { g with wrote := g.wrote ++ [f] }
  | _ => throw "a host run lists input, file, prints and wrote"

def shown (bs : List Nat) : String :=
  (String.fromUTF8? (ByteArray.mk (bs.map Nat.toUInt8).toArray)).getD s!"{bs}"

def finished : Raw → Raw
  | .app .first v => v
  | r => r

def checkHost (globals : List (String × Raw)) (toks : Array Tok) (clauses : List (Array Tok)) :
    Except String Unit := do
  let some (lhs, rhs) := splitArrow (toks.extract 1 toks.size)
    | throw "a host run is written: host term ⇒ result"
  let want ← expected globals rhs
  let g ← clauses.foldlM (given globals) ⟨⟨[], [], []⟩, [], []⟩
  let some (r, w) := (← checked (← term globals [] lhs)).serve fuel fuel g.world
    | throw s!"did not finish in {fuel} steps"
  if finished r != want then throw s!"runs to {repr (finished r)}, expected {repr want}"
  if w.printed != g.prints.map utf8 then
    throw s!"prints {repr (w.printed.map shown)}, expected {repr g.prints}"
  for (p, t) in g.wrote do
    if w.file p != some (utf8 t) then
      throw s!"{p} holds {repr (w.file p)}, expected the bytes of {repr t}"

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

def sources : List String := ["spec/core.md", "lib/prelude.md"]

def readSources (args : List String) : IO String := do
  let root := if ← System.FilePath.pathExists "../spec" then "../" else ""
  let paths := if args.isEmpty then sources.map (root ++ ·) else args
  return "\n".intercalate (← paths.mapM fun (path : String) ↦ IO.FS.readFile path)

def main (args : List String) : IO UInt32 := do
  let lines := splitLines (← readSources args).toList
  let globals ← match loadDefs (blocks "core-defs" lines) with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"definition: {e}")
  let mut passed := 0
  let mut failed := 0
  for b in blocks "core-runs" lines do
    let mut prev : Option Raw := none
    let mut rest := b
    while !rest.isEmpty do
      let line := rest.head!
      rest := rest.tail
      match lex line with
      | .error e =>
        IO.eprintln s!"FAIL {chars line}\n  {e}"
        failed := failed + 1
      | .ok toks =>
        if toks.isEmpty then continue
        let result ←
          if toks[0]? == some (Tok.ident "host") then do
            let mut clauses : List (Array Tok) := []
            while (rest.head?.bind fun l ↦ (lex l).toOption).any isClause do
              clauses := clauses ++ (lex rest.head!).toOption.toList
              rest := rest.tail
            pure ((checkHost globals toks clauses).map fun _ ↦ none)
          else pure (checkLine globals prev toks)
        match result with
        | .ok p =>
          prev := p
          passed := passed + 1
        | .error e =>
          IO.eprintln s!"FAIL {chars line}\n  {e}"
          failed := failed + 1
  IO.println s!"{globals.length} definitions, {passed} checks passed, {failed} failed"
  return if failed == 0 && passed > 0 then 0 else 1
