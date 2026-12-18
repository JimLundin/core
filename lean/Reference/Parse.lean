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
    else if c == '(' || c == ')' || c == '{' || c == '}' || c == ',' || c == '=' || c == '⇒' then
      lexFrom cs (acc.push (.sym (chars [c])))
    else if c == '[' || c == ']' then lexFrom cs (acc.push (.sym (chars [c])))
    else if isIdentStart c then
      lexFrom ((c :: cs).dropWhile isIdentChar)
        (acc.push (.ident (chars ((c :: cs).takeWhile isIdentChar))))
    else .error s!"unexpected character '{c}'"

def lex (cs : List Char) : Except String (Array Tok) := lexFrom cs #[]

def opensBracket (t : Tok) : Bool := t == .sym "(" || t == .sym "{" || t == .sym "["

def closesBracket (t : Tok) : Bool := t == .sym ")" || t == .sym "}" || t == .sym "]"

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

def joined (join : Raw → Raw → Raw) (unit : Raw) : List Raw → Raw
  | [] => unit
  | [item] => item
  | item :: rest => join item (joined join unit rest)

def isPair (toks : Array Tok) (i : Nat) : Bool :=
  match toks[i]?, toks[i + 1]?, toks[i + 2]? with
  | some (.ident _), some (.sym "="), some (.ident _) => true
  | _, _, _ => false

def startsArrow (toks : Array Tok) (i : Nat) : Bool :=
  if isPair toks i then (toks[i + 3]?).any isArrow
  else
    match toks[i]? with
    | some (.ident _) => (toks[i + 1]?).any isArrow &&
        (!isPair toks (i + 2) || (toks[i + 5]?).any isArrow)
    | _ => false

def bracketEnd (toks : Array Tok) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, depth, i =>
    match toks[i]? with
    | none => none
    | some t =>
      if opensBracket t then bracketEnd toks fuel (depth + 1) (i + 1)
      else if closesBracket t then
        if depth == 1 then some (i + 1) else bracketEnd toks fuel (depth - 1) (i + 1)
      else bracketEnd toks fuel depth (i + 1)

def atomEnd (toks : Array Tok) (i : Nat) : Option Nat :=
  match toks[i]? with
  | some (.ident _) => some (i + 1)
  | some t => if opensBracket t then bracketEnd toks (toks.size + 1) 0 i else none
  | none => none

def mirrored (toks : Array Tok) (i : Nat) : Option (Nat × Tok × String × String) :=
  match atomEnd toks i with
  | none => none
  | some j =>
    match toks[j]?, toks[j + 1]?, toks[j + 3]? with
    | some arrow, some (.ident word), some (.ident label) =>
      if isArrow arrow && isPair toks (j + 1) then some (j, arrow, word, label) else none
    | _, _, _ => none

abbrev Definitions := List (String × Raw)

private def visibleOpening (named : Definitions) (env : List String) (callee : Raw) :
    Except String String := do
  let signature ← match callee with
    | .name n =>
        let locals := env.length - named.length
        if n < locals then throw "a local argument needs an explicit call label"
        let some (_, value) := named[n - locals]? | throw "unknown call target"
        pure value
    | other => pure other
  match signature with
  | .opened label _ => return label
  | _ => throw "no unique opening is visible; supply a call label"

mutual

partial def expr (named : Option Definitions) (toks : Array Tok) (env : List String) (i : Nat) :
    Except String (Raw × Nat) := do
  if startsArrow toks i then
    let some (.ident label) := toks[i]? | throw "expected a name"
    if isPair toks i then
      let some (.ident word) := toks[i + 2]? | throw "expected a private word"
      let (body, j) ← expr named toks (word :: env) (i + 4)
      if toks[i + 3]? == some (.sym "|>") then return (.opened label body, j)
      else return (.closed label body, j)
    else
      let (body, j) ← expr named toks env (i + 2)
      if toks[i + 1]? == some (.sym "|>") then return (.bareOpen label body, j)
      else return (.bareClose label body, j)
  else
    let (left, j) ← operand named toks env i
    meetRest named toks env left j

partial def operand (named : Option Definitions) (toks : Array Tok) (env : List String) (i : Nat) :
    Except String (Raw × Nat) := do
  match mirrored toks i with
  | some (j, arrow, word, label) =>
    let (inner, k) ← atom named toks (word :: env) i
    if k != j then throw "expected an arrow"
    else if arrow == .sym "<|" then return (.opened label inner, j + 4)
    else return (.closed label inner, j + 4)
  | none =>
    let (callee, j) ← atom named toks env i
    calls named toks env callee j

partial def calls (named : Option Definitions) (toks : Array Tok) (env : List String)
    (callee : Raw) (i : Nat) : Except String (Raw × Nat) := do
  if toks[i]? != some (.sym "[") then return (callee, i)
  let some defs := named | throw "application brackets belong to the surface language"
  let (label, start) ← match toks[i + 1]?, toks[i + 2]? with
    | some (.ident label), some (.sym "=") => pure (label, i + 3)
    | _, _ => pure (← visibleOpening defs env callee, i + 1)
  let (argument, j) ← expr named toks env start
  if toks[j]? != some (.sym "]") then throw "expected ] after the call argument"
  calls named toks env (.meet callee (.bareClose label argument)) (j + 1)

partial def meetRest (named : Option Definitions) (toks : Array Tok) (env : List String)
    (left : Raw) (i : Nat) :
    Except String (Raw × Nat) := do
  if toks[i]? == some (.sym meetingMark) then
    if startsArrow toks (i + 1) then
      let (right, j) ← expr named toks env (i + 1)
      return (.meet left right, j)
    else
      let (right, j) ← operand named toks env (i + 1)
      meetRest named toks env (.meet left right) j
  else return (left, i)

partial def atom (named : Option Definitions) (toks : Array Tok) (env : List String) (i : Nat) :
    Except String (Raw × Nat) := do
  match toks[i]? with
  | some (.ident x) =>
    match indexOf x env with
    | some n => return (.name n, i + 1)
    | none => throw s!"{x} is not bound"
  | some (.sym "(") => items named toks env ")" Raw.product .one (i + 1) []
  | some (.sym "{") => items named toks env "}" Raw.sum .zero (i + 1) []
  | some t => throw s!"unexpected {repr t}"
  | none => throw "unexpected end of a term"

partial def items (named : Option Definitions) (toks : Array Tok) (env : List String)
    (closing : String)
    (join : Raw → Raw → Raw) (unit : Raw) (i : Nat) (done : List Raw) :
    Except String (Raw × Nat) := do
  if toks[i]? == some (.sym closing) then return (joined join unit done.reverse, i + 1)
  let (item, j) ← expr named toks env i
  match toks[j]? with
  | some (.sym ",") => items named toks env closing join unit (j + 1) (item :: done)
  | some (.sym c) =>
    if c == closing then return (joined join unit (item :: done).reverse, j + 1)
    else throw s!"expected , or {closing}"
  | _ => throw s!"expected , or {closing}"

end

def term (env : List String) (toks : Array Tok) (named : Option Definitions := none) :
    Except String Raw := do
  let (t, j) ← expr named toks env 0
  if j == toks.size then return t else throw "unexpected text after a term"

def namedThing (env : List String) (toks : Array Tok) (named : Option Definitions := none) :
    Except String (String × Raw) := do
  let thing ← term env toks named
  let arrow := if isPair toks 0 then 3 else 1
  match toks[arrow]?, thing with
  | some (Tok.sym "<|"), .closed label content =>
    if env.contains label then throw s!"{label} is defined twice" else return (label, content)
  | _, _ => throw "expected a closed name, Name <| term or Name = word <| term"

def openedOver (named : List (String × Raw)) (t : Raw) : Raw :=
  named.foldl (fun inner (label, content) ↦ .meet (.opened label inner) (.closed label content)) t

end Parse

end Core
