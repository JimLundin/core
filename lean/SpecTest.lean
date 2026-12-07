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

def items : Raw → List Raw
  | .merge left right => items left ++ items right
  | .empty => []
  | t => [t]

partial def canonical : Raw → Raw
  | .merge left right =>
    let sorted := (((items (.merge left right)).map canonical).filter (· != .empty)).toArray.qsort
      (fun a b ↦ toString (repr a) < toString (repr b))
    comma sorted.toList
  | .filled label content => .filled label (canonical content)
  | .opened label body => .opened label (canonical body)
  | .app f v => .app (canonical f) (canonical v)
  | .define v b => .define (canonical v) (canonical b)
  | t => t

def splitArrow (toks : Array Tok) : Option (Array Tok × Array Tok) :=
  match toks.findIdx? (· == Tok.sym "⇒") with
  | some i => some (toks.extract 0 i, toks.extract (i + 1) toks.size)
  | none => none

def checkLine (globals : List (String × Raw)) (toks : Array Tok) : Except String Unit := do
  let some (lhs, rhs) := splitArrow toks | throw "a check is written: term ⇒ result"
  let want ← runTerm (← term globals [] rhs)
  let actual ← runTerm (← term globals [] lhs)
  if canonical actual != canonical want then throw s!"runs to {repr actual}, expected {repr want}"

def loadDefs (bs : List (List (List Char))) : Except String (List (String × Raw)) := do
  let mut globals : List (String × Raw) := []
  for b in bs do
    for entry in entries b do
      match entry.toks >>= definition globals with
      | .ok d => globals := d :: globals
      | .error e => throw s!"{e}: {entry.text}"
  return globals

def sources : List String :=
  ["spec/core.md", "spec/effects.md"]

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
    for entry in entries b do
      match entry.toks >>= checkLine globals with
      | .ok () => passed := passed + 1
      | .error e =>
        IO.eprintln s!"FAIL {entry.text}\n  {e}"
        failed := failed + 1
  IO.println s!"{globals.length} definitions, {passed} checks passed, {failed} failed"
  return if failed == 0 && passed > 0 then 0 else 1
