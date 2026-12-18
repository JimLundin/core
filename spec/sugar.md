# Sugar

A pattern mirrors how a type is declared: a name, or a case's atom. Nothing that builds a value is read backwards. Every other way of writing a pattern, and every operator, is an abbreviation with an equation of its own. The left side is what is written; the right side is the core it stands for.

**Other spellings of the core.** None of these needs a type to rewrite.

```
(x)                         ≡  x                      parentheses around one thing group
{x}                         ≡  x
f[x = v]                    ≡  f <|> (x <| v)
f[x = u][y = v]             ≡  (f <|> (x <| u)) <|> (y <| v)
x <| v                      ≡  x = v                  closing a slot from outside is giving it
{ A: (x), B: (y) } |> body  ≡  { A: (x) |> body, B: (y) |> body }
```

The atom's four endings are these spellings side by side: `x: T` a slot, `x: T |> body` left open, `x: T = v` given here, `x: T <| v` closed from outside.

**Writing**

```
a newline between items     ≡  a comma
x |> body                   ≡  (x) |> body
t |> rest     t a test       ≡  (t) |> rest
x: T |> body                ≡  (x: T) |> body
f[x = u][y = v]             ≡  (f <|> (x <| u)) <|> (y <| v)
f[u, v]                     ≡  f[a = u, b = v]        for a header (a, b)
F[1]                        ≡  F[A = Int, 1]          a generic is inferred
```

**Lists.** `List` is declared `{ Nil: (), Cons: (head: T, tail: List[T]) }`.

```
[]                          ≡  Nil[]
[a, b]                      ≡  Cons[a, Cons[b, Nil[]]]
[a, ...xs]                  ≡  Cons[a, xs]
[...xs, ...ys]              ≡  Append[xs, ys]

[] |> p                     ≡  Nil: () |> p
[x, ...rest] |> p           ≡  Cons: (x, rest) |> p
[a, b] |> p                 ≡  Cons: (a, Cons: (b, Nil: ())) |> p
```

**Values and types where a pattern stands**

```
0 |> p                      ≡  n |> (n == 0) |> p
x: T |> p     x known        ≡  (x: T) |> p            a test, and x is a T in p
T |> p                      ≡  _: T |> p
(Zero: (), b) |> p          ≡  (a, b) |> Zero: () = a |> p
```

**Cases**

```
A: (x) = A[u] |> p          ≡  x = u |> p
A: (x) = B[u] |> p          fails, as a test does
A: (B: (y)) |> p            ≡  A: (x) |> B: (y) = x |> p
A: x                        ≡  A: (x)
```

**Arms**

```
{ A } |> { B }  <| v        ≡  { A } <| v,  or if no arm of A holds,  { B } <| v
{ A } |> b                  ≡  { A } |> { _ |> b }
F = { A: (x) |> p, … }      ≡  F = (e: T) |> { A: (x) |> p, … } <| e
```

**Operators.** Each is a function of the prelude, written between its arguments.

```
a + b      ≡  IntAdd[a, b]         a == b     ≡  Test[Equal[a, b]]
a - b      ≡  IntSub[a, b]         a != b     ≡  Test[Differ[a, b]]
a * b      ≡  IntMul[a, b]         a < b      ≡  Test[Less[a, b]]
-3         ≡  the number           a > b      ≡  Test[Greater[a, b]]
!t         ≡  Not[() |Fail> t]     a <= b     ≡  Test[AtMost[a, b]]
                                   a >= b     ≡  Test[AtLeast[a, b]]
```

Written between its arguments, a comparison is a test: it gives back the pair it compared, or performs `Fail`. `Not` holds exactly when its test fails.

**Text**

```
"ab"                        ≡  [97, 98]                 the list of its code points
"a \(x) b"                  ≡  TextJoin[["a ", x, " b"]]
```

**Effects**

```
|>                          ≡  |E> with nothing in E
Op[u] |> rest               ≡  _ = Op[u] |> rest
A: (x) |E> p    in a block   ≡  the row E, for that arm, added to the one around it
|Set> where Set: Type = { P, Q }   ≡  |P, Q>
Op: u |> a      Op an operation  ≡  (Op: u, k) |> k[a]
```

An arm that names an operation without `k` answers it, and the rest of the run goes on at once with the answer. An arm that does anything else with the rest names `k`: it drops it, keeps it for later, or resumes it with more state.

**Definitions**

```
F: (T) = v                  ≡  F = v, checked against T
a file                      ≡  the product of its definitions
```

What is left when all of this is expanded, and elaboration and the effects are restated by their equations, is the core: its six elements. Operators and comparisons, `==` among them, are prelude functions and are applied like any other.

## 3. The atom

- **`:` says what a slot holds.** `c: Text`. On a name already known it is a test, and on a union it narrows.
- **`=` gives the value here.** `c: Text = TextFirst[cs]`, or `c = TextFirst[cs]` with the type inferred. In a call it names a column: `Same[A = Int, 1]`. Giving a value to a name that already has one is an error that points to `==`.
- **`|>` leaves the slot open.** `c: Text |> body` is a function of `c`.
- **`<|` closes a slot from outside.** `m: Int <| n + 1` is `m: Int = n + 1`.
- **`==` asks whether two values are the same.** It is a comparison, like `<`.

The atom ends before any arrow. So `v: Nat |> v` is a function of a typed `v`, and a function type is grouped:

```
Apply = (k: ((n: Int) |> Int), x: Int) |> k[x]
Head: ((xs: List[Int]) |> Int) = { … }
```

Signatures are optional, and results are inferred across recursion, so most definitions have none.

## 4. The brackets

- `( )` is a product: all of its atoms hold. A product header takes them together and one arrow follows it.
- `{ }` is a sum: one of its atoms holds. A sum header has an arrow inside each case.
- `[ ]` applies, and only applies. `Num[7]` builds a value. Standing alone, `[a, b]` is a list.

```
Clamp = (lo: Int, hi: Int, n: Int) |Fail> (lo <= hi) |> {
  (n < lo) |> lo
  (n > hi) |> hi
  (n >= lo, n <= hi) |> n
}
```

Newlines separate items the way commas do. A chain is a header, then stages, then a body: a test or a binding followed by another arrow is a stage, and a stage that fails makes its arm fail, so the next one runs.

## 5. Cases

A case is written the way its type declares it, and a function out of a sum mirrors the type, label for label:

```
Expr: Type = {
  Num: (n: Int)
  Var: (name: Text)
  Add: (a: Expr, b: Expr)
  Sub: (a: Expr, b: Expr)
}

Eval = {
  Num: n |> n
  Var: name |Lookup> Lookup[name]
  Add: (a, b) |Fail, Lookup> Eval[a] + Eval[b]
  Sub: (a, b) |Fail, Lookup> Minus[Eval[a], Eval[b]]
}
```

- An arm is a case's atom, then the arrow: the same shape as a header.
- Since `(x)` is `x`, a case with one part is `Num: n`, and one with several is `Add: (a, b)`.
- Cases nest: `{ Add: (Num: n, _) |> n } |> 0`.
- Several columns are matched together by position: `(Zero: (), b) |> b`.
- Closed, a case takes a value apart, and fails if it is another case: `Add: (a, b) = e |> a`.
- Lists and literals are matched as they are written: `[] |> 0`, `[x, ...rest] |> x`.
- `{ arms } <| v` feeds a value in, and `{ … } |> { … }` means "otherwise".

A header states what arms share, once. A function with nothing to share is its arms alone, as `Eval` is.

## 6. Effects

An effect is a third part of a function type, beside what goes in and what comes out. It sits inside the arrow: `(a) |E> b`. `|>` is the same arrow with nothing inside.

**An effect is taken in through an arrow before it is used.** To perform an operation, or to call a function that performs one, an arrow around the call names it. Inside an arrow with nothing in it only pure functions can be called. A function that does not cover its input names `Fail`. Leaving either out is a compile-time error at the line that needs it.

Every arrow is the same kind of thing, on a definition, on an arm or on a function written inline. A row covers everything to its right, and an inner arrow adds to the ones around it. In `Eval` above, the `Num` arm is pure and says so by saying nothing.

**Handlers.** A handler interprets T(B) = B + F(T(B)): one arm for each operation and one for the finished value, which is B itself and so has no label. It is a block of arms like any function out of a sum.

```
Lookup: Effect = { Lookup: (name: Text) |> Int }
Minus = (x: Int, y: Int) |Fail> (x >= y) |> x - y
Env = {
  Lookup: name |> TextLength[name]
  v: Int |> v
}
Run = (e: Expr) |Fail> Env <Lookup| Eval[e]
```

An effect with several operations is one sum, and its name stands for all of them in a row:

```
Co: Effect = {
  Yield: () |> ()
  Say: (line: Text) |> ()
  Spawn: (task: Task) |> ()
}
Task: Type = (name: Text, run: (() |Co> ()))
```

By E3 a computation can also be taken apart without `<E|`, one step at a time, as the sum it is. Here `k` gives a computation that may ask again, so its row is written:

```
Steps = {
  (name, (Yield: (), k: (() |Co> ()))) |> Paused[Task[name, k]]
  (name, (Say: line, k: (() |Co> ()))) |> Said[line, Task[name, k]]
  (_, v: ()) |> Done[]
}
```

`h <E| c` runs `c` under `h`, which answers `E`. `Env` answers `Lookup` and goes on, so its arm leaves `k` out; `Steps` keeps the rest of the run, so it names `k`. Handling is deep: `k` resumes the rest of `c` under the same handler. `Run` answers `Lookup`, so only `Fail` is left on its arrow.

An effect generic has the kind `Effect`. A pure function fits wherever an effectful one is expected, so `Map` is written once and there is no function colouring:

```
Map: ((A: Type, E: Effect, B: Type)
  |> (f: ((A) |E> B), xs: List[A])
  |E> List[B]) = { … }
```

Calls to operations are written bare. Products evaluate left to right, which fixes where a computation pauses.

**Handlers that carry state.** Handlers that carry state need no new equation. By E3 a computation is a sum, so a handler with state is a recursive function over that sum with one more column:

```
Counting = {
  (next, (Fresh: (), k: ((Int) |Fresh, E> R))) |> Counting[next + 1, () |Fresh, E> k[next]]
  (_, v: R) |> v
}
```

`h <E| c` is the special case with no extra column, where the function passed along is always `h` itself.

## 7. Tests

The language has no Booleans. A test holds or fails.

- A comparison: `(a == b)`, `(n < lo)`.
- A colon on a known name: `x: Int |> x + 1`.
- A closed case: `Add: (a, b) = e`.
- A function that fails, or gives back what it tested: `IsDigit: ((c: Text) |Fail> Text)`.
- `!` turns a test around.

Where a flag would choose between two behaviours, pass the behaviour by name, or write two functions for the two states.

## 8. Precedence

Tightest first:

```
[ ]   *   +  -   :  =   comparisons   |>  <|   ,
```

- `+`, `-` and `*` are sugar for `IntAdd`, `IntSub` and `IntMul`. A `-` directly before a digit is a negative number.
- `:` and `=` take one operand on each side.
- Comparisons print in parentheses beside an arrow: `(n < lo) |> lo`.
- `|E>` is a bar, names, then `>`. `<E|` is `<` tight against its names. A space after `<` matters: `n < lo |Fail> x` is a comparison.

## 9. Modules

A file is a module: a product of definitions, `Name = value`. Its leading names embed other modules, and a body after the definitions is the program:

```
(Prelude, Ex) |> { (Kindly[3], Next[4]) }
```

`Run` on `Sub[Add[Num[7], Var["abc"]], Num[2]]` gives 8.

## Principles

- **The equations are the constraint.** A construct that breaks one is wrong, or is written down as an exception.
- **Errors at compile time.** Coverage, effects, narrowing and rebinding are checked before anything runs, and an error names the fix.
- **No keywords.** Meaning comes from the atom, the arrows and the brackets.
- **Few brackets.** Precedence was chosen by counting what each choice costs in the real programs.
- **A signature describes; it never changes what a body means.**

- **No compatibility with earlier syntax, under any circumstances.** When a form changes, the old one stops being read. Nothing is kept to ease a transition.

## Named application

A named argument closes its public label around the whole argument. Successive brackets meet in order.

```surface-translates
Greet[who = Ada] ⇒ Greet <|> (who <| Ada)
And[left = True][right = False] ⇒ (And <|> (left <| True)) <|> (right <| False)
```

```surface-runs
Greet[who = Ada] ⇒ Hello <| Ada
And[left = True][right = False] ⇒ False
```
