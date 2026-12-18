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
  | collecting (tag : List Char) (lines : List (List Char))

def isBlockTag (tag : List Char) : Bool :=
  ["core-defs", "core-runs", "surface-defs", "surface-runs", "surface-refuses",
    "surface-translates"].contains (chars tag)

def blocksFrom :
    List (List Char) → Mode → List (List Char × List (List Char)) →
      List (List Char × List (List Char))
  | [], _, acc => acc.reverse
  | l :: ls, .outside, acc =>
    if isFence l then
      if isBlockTag (info l) then blocksFrom ls (.collecting (info l) []) acc
      else blocksFrom ls .other acc
    else blocksFrom ls .outside acc
  | l :: ls, .other, acc =>
    if isFence l then blocksFrom ls .outside acc else blocksFrom ls .other acc
  | l :: ls, .collecting tag cur, acc =>
    if isFence l then blocksFrom ls .outside ((tag, cur.reverse) :: acc)
    else blocksFrom ls (.collecting tag (l :: cur)) acc

def blocks (lines : List (List Char)) : List (List Char × List (List Char)) :=
  blocksFrom lines .outside []

def runTerm (t : Raw) : Except String Raw :=
  match t.runFinished fuel with
  | some r => .ok r
  | none => .error s!"did not finish in {fuel} steps"

def addends : Raw → List Raw
  | .sum left right => addends left ++ addends right
  | .zero => []
  | t => [t]

def factors : Raw → List Raw
  | .product left right => factors left ++ factors right
  | .one => []
  | t => [t]

def sorted (ts : List Raw) : List Raw :=
  (ts.toArray.qsort (fun a b ↦ toString (repr a) < toString (repr b))).toList

partial def canonical : Raw → Raw
  | .sum left right => joined Raw.sum .zero (sorted ((addends (.sum left right)).map canonical))
  | .product left right =>
    joined Raw.product .one (sorted ((factors (.product left right)).map canonical))
  | .closed label content => .closed label (canonical content)
  | .opened label body => .opened label (canonical body)
  | .meet left right =>
    match sorted [canonical left, canonical right] with
    | [first, second] => .meet first second
    | _ => .meet left right
  | t => t

def splitArrow (toks : Array Tok) : Option (Array Tok × Array Tok) :=
  match toks.findIdx? (· == Tok.sym "⇒") with
  | some i => some (toks.extract 0 i, toks.extract (i + 1) toks.size)
  | none => none

def readTerm (named : Definitions) (toks : Array Tok) (surface : Bool) : Except String Raw := do
  return openedOver named (← term (named.map (·.1)) toks (if surface then some named else none))

def checkLine (named : Definitions) (toks : Array Tok) (tag : String) : Except String Unit := do
  if tag == "surface-refuses" then
    if (readTerm named toks true).isOk then throw "expected elaboration to refuse the term"
    return ()
  let some (lhs, rhs) := splitArrow toks | throw "a check is written: term ⇒ result"
  let expected ← readTerm named rhs (tag == "surface-runs")
  let program ← readTerm named lhs (tag.startsWith "surface-")
  if tag == "surface-translates" then
    if program != expected then throw "unexpected Core translation"
    return ()
  let want ← runTerm expected
  let actual ← runTerm program
  if canonical actual != canonical want then throw s!"runs to {repr actual}, expected {repr want}"

def refused : List String :=
  ["Ada", "x |> x", "x <| x", "x = b |> c", "x = w <| b", "( b, c ) <| c = y <| b = x"]

def refusedCorrectly (text : String) : Bool :=
  match lex text.toList >>= term [] with
  | .ok _ => false
  | .error _ => true

def sources : List String :=
  ["spec/core.md", "spec/sugar.md", "spec/elaboration.md"]

def readSources (args : List String) : IO String := do
  let root := if ← System.FilePath.pathExists "../spec" then "../" else ""
  let paths := if args.isEmpty then sources.map (root ++ ·) else args
  return "\n".intercalate (← paths.mapM fun (path : String) ↦ IO.FS.readFile path)

def main (args : List String) : IO UInt32 := do
  let lines := splitLines (← readSources args).toList
  let mut named : List (String × Raw) := []
  let mut passed := 0
  let mut failed := 0
  for text in refused do
    if refusedCorrectly text then passed := passed + 1
    else
      IO.eprintln s!"FAIL {text}\n  is read, but should be refused"
      failed := failed + 1
  for (tag, b) in blocks lines do
    for entry in entries b do
      if (chars tag).endsWith "-defs" then
        let surface := if chars tag == "surface-defs" then some named else none
        match entry.toks >>= (fun ts ↦ namedThing (named.map (·.1)) ts surface) with
        | .ok thing => named := thing :: named
        | .error e => throw (IO.userError s!"named thing: {e}: {entry.text}")
      else
        match entry.toks >>= (fun ts ↦ checkLine named ts (chars tag)) with
        | .ok () => passed := passed + 1
        | .error e =>
          IO.eprintln s!"FAIL {entry.text}\n  {e}"
          failed := failed + 1
  IO.println s!"{named.length} named things, {passed} checks passed, {failed} failed"
  return if failed == 0 && passed > 0 then 0 else 1
