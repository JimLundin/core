import Reference.Interp

namespace Core

namespace Parse

inductive Tok where
  | ident : String → Tok
  | sym : String → Tok
  deriving Repr, BEq, Inhabited

def chars (cs : List Char) : String := cs.foldl String.push ""

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

partial def lexFrom : List Char → Array Tok → Except String (Array Tok)
  | [], acc => .ok acc
  | c :: cs, acc =>
    if c.isWhitespace then lexFrom cs acc
    else if c == '|' && cs.head? == some '>' then lexFrom cs.tail (acc.push (.sym "|>"))
    else if c == '<' && cs.head? == some '|' then lexFrom cs.tail (acc.push (.sym "<|"))
    else if c == '(' || c == ')' || c == '{' || c == '}' || c == ',' || c == '=' || c == '⇒' then
      lexFrom cs (acc.push (.sym (chars [c])))
    else if isIdentStart c then
      lexFrom ((c :: cs).dropWhile isIdentChar)
        (acc.push (.ident (chars ((c :: cs).takeWhile isIdentChar))))
    else .error s!"unexpected character '{c}'"

def lex (cs : List Char) : Except String (Array Tok) := lexFrom cs #[]

def opensBracket (t : Tok) : Bool := t == .sym "(" || t == .sym "{"

def closesBracket (t : Tok) : Bool := t == .sym ")" || t == .sym "}"

def needsRightSide (t : Tok) : Bool :=
  t == .sym "|>" || t == .sym "<|" || t == .sym "=" || t == .sym "⇒"

def openBrackets (toks : Array Tok) : Int :=
  toks.foldl
    (fun depth t ↦
      if opensBracket t then depth + 1
      else if closesBracket t then depth - 1
      else depth)
    0

def continues (toks : Array Tok) : Bool :=
  openBrackets toks > 0 || toks.back?.any needsRightSide

def newlineIsComma (last first : Tok) : Bool :=
  !(opensBracket last || last == .sym "," || needsRightSide last || closesBracket first)

def joinLine (before line : Array Tok) : Array Tok :=
  match before.back?, line[0]? with
  | some last, some first =>
    if newlineIsComma last first then before.push (.sym ",") ++ line else before ++ line
  | _, _ => before ++ line

structure Entry where
  text : String
  toks : Except String (Array Tok)
  deriving Inhabited

def entriesFrom : List (List Char) → Option (String × Array Tok) → List Entry → List Entry
  | [], none, done => done.reverse
  | [], some (text, _), done =>
    (⟨text, .error "the block ends inside a bracket or before a right side"⟩ :: done).reverse
  | line :: rest, unfinished, done =>
    let text :=
      match unfinished with
      | none => chars line
      | some (above, _) => above ++ "\n" ++ chars line
    match lex line with
    | .error e => entriesFrom rest none (⟨text, .error e⟩ :: done)
    | .ok toks =>
      if toks.isEmpty then entriesFrom rest unfinished done
      else
        let joined :=
          match unfinished with
          | none => toks
          | some (_, before) => joinLine before toks
        if continues joined then entriesFrom rest (some (text, joined)) done
        else entriesFrom rest none (⟨text, .ok joined⟩ :: done)

def entries (lines : List (List Char)) : List Entry := entriesFrom lines none []

def lookup {α : Type} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, t) :: rest => if y == x then some t else lookup x rest

def indexOf (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexOf x ys).map (· + 1)

structure Ctx where
  toks : Array Tok
  globals : List (String × Raw)

def resolve (cx : Ctx) (env : List String) (x : String) : Raw :=
  match indexOf x env with
  | some i => .name i
  | none => (lookup x cx.globals).getD (.index x)

def insertEntry (label : String) (value : Raw) : Raw → Except String Raw
  | .entry other otherValue rest =>
    if label == other then .error s!"the label {label} is written twice in one map"
    else if label < other then .ok (.entry label value (.entry other otherValue rest))
    else do return .entry other otherValue (← insertEntry label value rest)
  | rest => .ok (.entry label value rest)

mutual

partial def expr (cx : Ctx) (env : List String) (i : Nat) : Except String (Raw × Nat) := do
  match cx.toks[i]?, cx.toks[i + 1]? with
  | some (.ident x), some (.sym "|>") =>
    let (b, j) ← expr cx (x :: env) (i + 2)
    return (.fn b, j)
  | some (.ident x), some (.sym "=") =>
    let (v, j) ← app cx (x :: env) (i + 2)
    match cx.toks[j]? with
    | some (.sym "|>") =>
      let (b, k) ← expr cx (x :: env) (j + 1)
      return (.define v b, k)
    | _ => throw s!"expected |> after the value of {x}"
  | _, _ => app cx env i

partial def app (cx : Ctx) (env : List String) (i : Nat) : Except String (Raw × Nat) := do
  let (f, j) ← atom cx env i
  appRest cx env f j

partial def appRest (cx : Ctx) (env : List String) (f : Raw) (i : Nat) :
    Except String (Raw × Nat) := do
  match cx.toks[i]? with
  | some (.sym "<|") =>
    let (v, j) ← atom cx env (i + 1)
    appRest cx env (.app f v) j
  | _ => return (f, i)

partial def atom (cx : Ctx) (env : List String) (i : Nat) : Except String (Raw × Nat) := do
  match cx.toks[i]? with
  | some (.ident x) => return (resolve cx env x, i + 1)
  | some (.sym "(") =>
    let (e, j) ← expr cx env (i + 1)
    match cx.toks[j]? with
    | some (.sym ")") => return (e, j + 1)
    | _ => throw "expected )"
  | some (.sym "{") =>
    match cx.toks[i + 1]? with
    | some (.sym "}") => return (.empty, i + 2)
    | _ => mapEntries cx env (i + 1) .empty
  | some t => throw s!"unexpected {repr t}"
  | none => throw "unexpected end of a term"

partial def mapEntries (cx : Ctx) (env : List String) (i : Nat) (map : Raw) :
    Except String (Raw × Nat) := do
  let some (.ident label) := cx.toks[i]? | throw "an entry is written: label = term"
  if cx.toks[i + 1]? != some (.sym "=") then throw "an entry is written: label = term"
  let (value, j) ← expr cx env (i + 2)
  let map ← insertEntry label value map
  match cx.toks[j]? with
  | some (.sym ",") => mapEntries cx env (j + 1) map
  | some (.sym "}") => return (map, j + 1)
  | _ => throw "expected , or }"

end

def term (globals : List (String × Raw)) (env : List String) (toks : Array Tok) :
    Except String Raw := do
  let (t, j) ← expr ⟨toks, globals⟩ env 0
  if j == toks.size then return t else throw "unexpected text after a term"

def definition (globals : List (String × Raw)) (toks : Array Tok) :
    Except String (String × Raw) := do
  match toks[0]?, toks[1]? with
  | some (Tok.ident x), some (Tok.sym "=") =>
    let body ← term globals [x] (toks.extract 2 toks.size)
    let t := if body.mentions 0 then Raw.define body body else body.subst 0 .empty
    return (x, t)
  | _, _ => throw "expected a definition, Name = term"

end Parse

end Core
