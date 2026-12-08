import Reference.Parse
import Reference.Rules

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

def isBlockTag (tag : List Char) : Bool := tag == "core-defs".toList || tag == "core-runs".toList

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
  | .meet left right => .meet (canonical left) (canonical right)
  | t => t

def splitArrow (toks : Array Tok) : Option (Array Tok × Array Tok) :=
  match toks.findIdx? (· == Tok.sym "⇒") with
  | some i => some (toks.extract 0 i, toks.extract (i + 1) toks.size)
  | none => none

def readTerm (named : List (String × Raw)) (toks : Array Tok) : Except String Raw := do
  return openedOver named (← term (named.map (·.1)) toks)

def checkLine (named : List (String × Raw)) (toks : Array Tok) : Except String Unit := do
  let some (lhs, rhs) := splitArrow toks | throw "a check is written: term ⇒ result"
  let want ← runTerm (← readTerm named rhs)
  let actual ← runTerm (← readTerm named lhs)
  if canonical actual != canonical want then throw s!"runs to {repr actual}, expected {repr want}"

def refused : List String :=
  ["Ada", "x |> y", "x <| y", "x <| x", "(x |> x) <|> Ada", "x = Ada <| () |> x"]

def refusedDefinitions : List String :=
  ["Loop <| Loop", "Down <| { Zero |> Zero <| (), Succ |> Down <|> Succ }"]

def definitionRefusedCorrectly (text : String) : Bool :=
  match lex text.toList >>= namedThing [] with
  | .ok _ => false
  | .error _ => true

def refusedCorrectly (text : String) : Bool :=
  match lex text.toList >>= term [] with
  | .ok _ => false
  | .error _ => true

def proved : List (String × Raw) :=
  [("Again", Raw.again), ("D", Raw.countDown)]

def sources : List String :=
  ["spec/core.md", "spec/effects.md", "spec/host.md", "lib/prelude.md"]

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
  for text in refusedDefinitions do
    if definitionRefusedCorrectly text then passed := passed + 1
    else
      IO.eprintln s!"FAIL {text}\n  is defined, but should be refused"
      failed := failed + 1
  for (tag, b) in blocks lines do
    for entry in entries b do
      if tag == "core-defs".toList then
        match entry.toks >>= namedThing (named.map (·.1)) with
        | .ok thing => named := thing :: named
        | .error e => throw (IO.userError s!"named thing: {e}: {entry.text}")
      else
        match entry.toks >>= checkLine named with
        | .ok () => passed := passed + 1
        | .error e =>
          IO.eprintln s!"FAIL {entry.text}\n  {e}"
          failed := failed + 1
  for (label, term) in proved do
    if named.lookup label == some term then passed := passed + 1
    else
      IO.eprintln s!"FAIL {label}\n  is not the term the theorems are about"
      failed := failed + 1
  IO.println s!"{named.length} named things, {passed} checks passed, {failed} failed"
  return if failed == 0 && passed > 0 then 0 else 1
