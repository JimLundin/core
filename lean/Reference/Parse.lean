import Reference.Host
import Reference.Check

namespace Core

namespace Parse

inductive Tok where
  | ident : String → Tok
  | num : Int → Tok
  | text : String → Tok
  | sym : String → Tok
  deriving Repr, BEq, Inhabited

def chars (cs : List Char) : String := cs.foldl String.push ""

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

def digitsValue (ds : List Char) : Nat := ds.foldl (fun n d ↦ n * 10 + (d.toNat - '0'.toNat)) 0

partial def lexText : List Char → String → Except String (String × List Char)
  | [], _ => .error "a text is not closed"
  | '"' :: cs, acc => .ok (acc, cs)
  | '\\' :: '"' :: cs, acc => lexText cs (acc.push '"')
  | '\\' :: '\\' :: cs, acc => lexText cs (acc.push '\\')
  | '\\' :: _, _ => .error "in a text, a backslash comes before a quote or a backslash"
  | c :: cs, acc => lexText cs (acc.push c)

partial def lexFrom : List Char → Array Tok → Except String (Array Tok)
  | [], acc => .ok acc
  | c :: cs, acc =>
    if c.isWhitespace then lexFrom cs acc
    else if c == '"' then do
      let (t, rest) ← lexText cs ""
      lexFrom rest (acc.push (.text t))
    else if c == '|' && cs.head? == some '>' then lexFrom cs.tail (acc.push (.sym "|>"))
    else if c == '<' && cs.head? == some '|' then lexFrom cs.tail (acc.push (.sym "<|"))
    else if c == '(' || c == ')' || c == '{' || c == '}' || c == ',' || c == '=' || c == '⇒' then
      lexFrom cs (acc.push (.sym (chars [c])))
    else if c.isDigit then
      lexFrom ((c :: cs).dropWhile Char.isDigit)
        (acc.push (.num (digitsValue ((c :: cs).takeWhile Char.isDigit))))
    else if c == '-' && (cs.head?.map Char.isDigit).getD false then
      lexFrom (cs.dropWhile Char.isDigit)
        (acc.push (.num (-(digitsValue (cs.takeWhile Char.isDigit) : Int))))
    else if isIdentStart c then
      lexFrom ((c :: cs).dropWhile isIdentChar)
        (acc.push (.ident (chars ((c :: cs).takeWhile isIdentChar))))
    else .error s!"unexpected character '{c}'"

def lex (cs : List Char) : Except String (Array Tok) := lexFrom cs #[]

def preludeMaps : List (String × Raw) :=
  [("Int", .int), ("Unit", .unitMap), ("First", .first), ("Second", .second),
   ("IntAdd", .op .intAdd), ("IntSub", .op .intSub), ("IntMul", .op .intMul),
   ("IntDiv", .op .intDiv), ("IntMod", .op .intMod),
   ("Less", .op .less), ("Greater", .op .greater), ("AtMost", .op .atMost),
   ("AtLeast", .op .atLeast), ("Equal", .op .equal), ("Differ", .op .differ)]

def hostOps : List (String × HostOp) :=
  [("Print", .print), ("Read", .read), ("Write", .write)]

def lookup {α : Type} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, t) :: rest => if y == x then some t else lookup x rest

def indexOf (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (indexOf x ys).map (· + 1)

structure Ctx where
  toks : Array Tok
  globals : List (String × Raw)

def resolve (cx : Ctx) (env : List String) (x : String) : Except String Raw :=
  match indexOf x env with
  | some i => .ok (.name i)
  | none =>
    match lookup x cx.globals with
    | some t => .ok t
    | none =>
      match lookup x preludeMaps with
      | some t => .ok t
      | none => .error s!"unknown name {x}"

def nest (k : Raw → Raw → Raw) : List Raw → Raw
  | [] => .unit
  | [x] => x
  | x :: xs => k x (nest k xs)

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
  | some (.sym "("), _ =>
    match cx.toks[i + 1]?, cx.toks[i + 2]?, cx.toks[i + 3]?, cx.toks[i + 4]?, cx.toks[i + 5]? with
    | some (.ident a), some (.sym ","), some (.ident b), some (.sym ")"), some (.sym "|>") =>
      let (body, j) ← expr cx (b :: a :: env) (i + 6)
      return (.fnPair body, j)
    | _, _, _, _, _ => app cx env i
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
  | some (.ident "Input") =>
    match cx.toks[i + 1]?, cx.toks[i + 2]? with
    | some (.sym "<|"), some (.ident "Int") => return (.input, i + 3)
    | _, _ => throw "an input says its shape: Input <| Int"
  | some (.ident x) =>
    match lookup x hostOps with
    | some h =>
      match cx.toks[i + 1]? with
      | some (.sym "<|") =>
        let (v, j) ← atom cx env (i + 2)
        return (.pair (.host h false) v, j)
      | _ => throw s!"an operation of the host is written with its argument: {x} <| v"
    | none => return (← resolve cx env x, i + 1)
  | some (.num n) => return (.lit n, i + 1)
  | some (.text t) => return (Raw.ofText t, i + 1)
  | some (.sym "(") =>
    match cx.toks[i + 1]? with
    | some (.sym ")") => return (.unit, i + 2)
    | _ =>
      let (xs, j) ← items cx env (i + 1) ")"
      return (nest .pair xs, j)
  | some (.sym "{") =>
    match cx.toks[i + 1]? with
    | some (.sym "}") => return (.noArms, i + 2)
    | _ =>
      let (xs, j) ← items cx env (i + 1) "}"
      return (nest .block xs, j)
  | some t => throw s!"unexpected {repr t}"
  | none => throw "unexpected end of a term"

partial def items (cx : Ctx) (env : List String) (i : Nat) (close : String) :
    Except String (List Raw × Nat) := do
  let (e, j) ← expr cx env i
  match cx.toks[j]? with
  | some (.sym ",") =>
    let (rest, k) ← items cx env (j + 1) close
    return (e :: rest, k)
  | some (.sym s) =>
    if s == close then return ([e], j + 1) else throw s!"expected {close}, found {s}"
  | _ => throw s!"expected {close}"

end

def term (globals : List (String × Raw)) (env : List String) (toks : Array Tok) :
    Except String Raw := do
  let (t, j) ← expr ⟨toks, globals⟩ env 0
  if j == toks.size then return t else throw "unexpected text after a term"

def checked (t : Raw) : Except String Raw :=
  if t.wellFounded then .ok t
  else .error "refused: a definition uses its own name on something not smaller"

def definition (globals : List (String × Raw)) (toks : Array Tok) :
    Except String (String × Raw) := do
  match toks[0]?, toks[1]? with
  | some (Tok.ident x), some (Tok.sym "=") =>
    let body ← term globals [x] (toks.extract 2 toks.size)
    let t := if body.mentions 0 then Raw.define body body else body.subst 0 .unit
    return (x, ← checked t)
  | _, _ => throw "expected a definition, Name = term"

end Parse

end Core
