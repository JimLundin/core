import Reference.Interp

namespace Core

namespace Parse

def meetingMark : String := "<|>"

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
    else if meetingMark.toList.isPrefixOf (c :: cs) then
      lexFrom ((c :: cs).drop meetingMark.length) (acc.push (.sym meetingMark))
    else if c == '|' && cs.head? == some '>' then lexFrom cs.tail (acc.push (.sym "|>"))
    else if c == '<' && cs.head? == some '|' then lexFrom cs.tail (acc.push (.sym "<|"))
    else if c == '(' || c == ')' || c == '{' || c == '}' || c == ',' || c == '⇒' then
      lexFrom cs (acc.push (.sym (chars [c])))
    else if isIdentStart c then
      lexFrom ((c :: cs).dropWhile isIdentChar)
        (acc.push (.ident (chars ((c :: cs).takeWhile isIdentChar))))
    else .error s!"unexpected character '{c}'"

def lex (cs : List Char) : Except String (Array Tok) := lexFrom cs #[]

def opensBracket (t : Tok) : Bool := t == .sym "(" || t == .sym "{"

def closesBracket (t : Tok) : Bool := t == .sym ")" || t == .sym "}"

def isArrow (t : Tok) : Bool := t == .sym "|>" || t == .sym "<|"

def needsRightSide (t : Tok) : Bool :=
  isArrow t || t == .sym meetingMark || t == .sym "⇒"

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

def indexOf (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexOf x ys).map (· + 1)

def comma : List Raw → Raw
  | [] => .empty
  | [item] => item
  | item :: rest => .merge item (comma rest)

def startsArrow (toks : Array Tok) (i : Nat) : Bool :=
  match toks[i]?, toks[i + 1]? with
  | some (.ident _), some t => isArrow t
  | _, _ => false

mutual

partial def expr (toks : Array Tok) (env : List String) (i : Nat) :
    Except String (Raw × Nat) := do
  match toks[i]?, toks[i + 1]? with
  | some (.ident x), some (.sym "|>") =>
    let (body, j) ← expr toks (x :: env) (i + 2)
    return (.opened x body, j)
  | some (.ident x), some (.sym "<|") =>
    let (content, j) ← expr toks env (i + 2)
    return (.filled x content, j)
  | _, _ =>
    let (left, j) ← atom toks env i
    meetRest toks env left j

partial def meetRest (toks : Array Tok) (env : List String) (left : Raw) (i : Nat) :
    Except String (Raw × Nat) := do
  if toks[i]? == some (.sym meetingMark) then
    if startsArrow toks (i + 1) then
      let (right, j) ← expr toks env (i + 1)
      return (.meet left right, j)
    else
      let (right, j) ← atom toks env (i + 1)
      meetRest toks env (.meet left right) j
  else return (left, i)

partial def atom (toks : Array Tok) (env : List String) (i : Nat) :
    Except String (Raw × Nat) := do
  match toks[i]? with
  | some (.ident x) =>
    match indexOf x env with
    | some n => return (.name n, i + 1)
    | none => throw s!"{x} is not bound"
  | some (.sym "(") => items toks env ")" (i + 1) []
  | some (.sym "{") => items toks env "}" (i + 1) []
  | some t => throw s!"unexpected {repr t}"
  | none => throw "unexpected end of a term"

partial def items (toks : Array Tok) (env : List String) (closing : String) (i : Nat)
    (done : List Raw) : Except String (Raw × Nat) := do
  if toks[i]? == some (.sym closing) then return (comma done.reverse, i + 1)
  let (item, j) ← expr toks env i
  match toks[j]? with
  | some (.sym ",") => items toks env closing (j + 1) (item :: done)
  | some (.sym c) =>
    if c == closing then return (comma (item :: done).reverse, j + 1)
    else throw s!"expected , or {closing}"
  | _ => throw s!"expected , or {closing}"

end

def term (env : List String) (toks : Array Tok) : Except String Raw := do
  let (t, j) ← expr toks env 0
  if j == toks.size then return t else throw "unexpected text after a term"

def namedThing (env : List String) (toks : Array Tok) : Except String (String × Raw) := do
  let thing ← term env toks
  match toks[1]?, thing with
  | some (Tok.sym "<|"), .filled label content =>
    if env.contains label then throw s!"{label} is defined twice" else return (label, content)
  | _, _ => throw "expected a filled name, Name <| term"

def openedOver (named : List (String × Raw)) (t : Raw) : Raw :=
  named.foldl (fun inner (label, content) ↦ .meet (.opened label inner) (.filled label content)) t

end Parse

end Core
