# Core: the language as it stands

2026-11-29 · Jim

## 1. The core, by equation

The language is defined by equations, in four layers. Only the first has to be proven sound; the others are restated into it. `≡` means the two sides are the same program.

1. **Core.** Slots, the two arrows, products, sums, cases, application, recursion. No effects, no tests, nothing left out.
2. **Effects, defined in the core.** A row is a sum, and performing, sequencing and handling are functions over it. Failing is an effect, so tests live here too.
3. **Elaboration.** Fills in what was left out because the rest fixes it.
4. **Sugar** (section 2). Notation rewritten into the layers above.

A program is restated downwards: sugar away, then elaboration, then effects, and what is left is core. The implementation is an encoding of the core and of the three restatements, and the core is what it is optimized for.

What has to be shown: that the core's equations are consistent, and that each restatement takes a well-typed program to a well-typed core program. The equations of layers 2 to 4 are then definitions or theorems, not axioms.

### One track

There is one way a program runs, and compiling is the first part of it.

```
1. written program          with sugar, colons, things left out
       |  desugar
2. core term                six elements, no types; every check is an application  T <| v
       |  run with what is known       rules D, B, S, E
3. residual program         everything that could be decided has been
       |  run with more input          the same rules
4. result
```

- **One interpreter.** It runs a term until nothing more can run. There is no checker beside it. Compiling is running with some input missing; what cannot be decided is left in the residual program.
- **Any number of times.** A residual program can be run again when more input arrives, and again after that. Running, supplying input and running again gives what supplying the input first and running once gives. With all input present at compile time, the whole program runs away to its result.
- **A check is an application.** A type is a map that gives back what it accepts. Running a check at compile time has three outcomes: it gives the value back and disappears; it fails, which is a compile-time error; or it depends on input not yet there, and then it stays and the arrow around it names `Fail`.
- **Shapes are always decided.** Whether a value is an `Int`, a pair or a given case is known at compile time, because every value comes from a literal, a case, or a prelude operation that says what it gives. Only a further condition on a value of known shape, such as small or trimmed, can be left for later.
- **The typed core is a point on the track, not a second track.** A term in `lean/Core.lean` is a stage-3 program in which every shape check was decided. The theorems there say such a program cannot get stuck and always finishes. A check that was left behind is a run with `Fail`, as in `lean/Effects.lean`.
- **The Lean interpreter is the reference.** `lean/Interp.lean` runs written core terms by the four rules. It is small and slow and is what gets proved. The OCaml implementation is the fast one, and is to be compared against it on the same core terms.

| Arrow | What has to hold | Status |
|---|---|---|
| 1 to 2 | each sugar rule keeps the meaning | proved, `Sugar.lean` |
| 2 to 3 | running early does not change the final result | checked on examples; not proved |
| 2 to 3 | when every shape check is decided, the residual is a term of the typed core | not proved |
| stage 3 | a term of the typed core cannot get stuck and always finishes | proved, `Core.lean` |
| 3 to 4 | the interpreter gives the value the typed core term means | checked on examples; not proved |

**The reference implementation.** `lean/`, built with `lake build`, no comments. It stands alone and is what the OCaml implementation is to be compared against.

| File | Lines | Holds |
|---|---|---|
| `Calculus.lean` | 46 | written terms: the six elements, `Fail`, "otherwise", and five prelude maps; substitution |
| `Interp.lean` | 79 | one step by the rules; run until nothing more can run; supply an input |
| `Rules.lean` | 57 | theorems that the interpreter obeys the equations |
| `Tests.lean` | 115 | programs and what they run to |

A function applied outside what it accepts fails; nothing gets stuck. The only reason a term stops running is that it waits for input. A definition that uses its own name is one form, as D says.

| Equation | Theorem in `Rules.lean` |
|---|---|
| D | `D`: a definition steps to its body with the definition for its name |
| S | `S`, `S_pair`: a function applied to a value steps to its body with the value for the name |
| B | `B_first`, `B_second` |
| E | `E`, by way of `lift_subst` |
| F1 | `F1_fail`, `F1_value` |
| a check | `check_int`, `check_int_fails` |

**Running early.** `Staging.lean`, 73 lines, is the start of the proof that running before all input is there does not change the result. It has two parts, and the first is done.

- Proved: each rule gives the same term whether an input is supplied before the rule is used or after. `supply_S` and `supply_D` state it for S and D; B needs no argument. Underneath is `subst_subst_closed`: supplying a value and filling a slot can be done in either order.
- Not proved: that when several steps are possible, the order in which they are taken does not matter. With that, the two parts give the whole statement: run, supply, run again equals supply, then run.

**How the model connects.** `lean/model/` holds the earlier proofs: the typed core, the two type laws, effects and sugar. They are about meanings given directly in Lean, and they are not about this interpreter. Today the two are linked by nothing but agreement on examples. The model stays for two reasons: its theorems (E1 to E6, H1 to H3, the list laws) are the statements to prove next about the interpreter, and it is the only place where "a program whose shape checks are all decided always finishes" is proved. Each part of it can go once its theorems are stated on the interpreter.

**Types as maps.** `lean/Tests.lean` defines types as written core terms and runs them. Each gives back what it accepts and fails otherwise.

```
Int                                               a prelude map
Small    = n |> Less <| (Int <| n, 10)
PairOf   = (A, B) |> ((a, b) |> (A <| a, B <| b))
EitherOf = (A, B) |> { a |> First <| (A <| a), b |> Second <| (B <| b) }
ArrowOf  = (A, B) |> (f |> (x |> B <| (f <| (A <| x))))
Tuple    = { z |> Unit, n |> PairOf <| (Int, Tuple <| n) }
```

A natural number, for reference:

```
Zero = First <| ()
Succ = n |> Second <| n
Nat  = { z |> First <| (Unit <| z), n |> Second <| (Nat <| n) }
Add  = (a, b) |> { z |> b, n |> Succ <| (Add <| (n, b)) } <| a
```

`Nat <| two` runs to two; `Nat <| (Succ <| 7)` fails; `Add <| (two, two)` runs to four; `Add <| (two, input)` runs to `Succ <| (Succ <| input)`.

A product of maps works part by part; a sum of maps is a block; an arrow wraps a function so that what goes in and what comes out are both checked; a type computed from a value is a function that gives a map. Checked by running:

| Check | Runs to |
|---|---|
| `Small <\| 3` | *(lost in the doc)* |
| `Small <\| 30` | *(lost in the doc)* |
| `Small <\| input` | *(lost in the doc)* |
| that residual, with 3 supplied | 3 |
| that residual, with 30 supplied | fails |
| `(Tuple <\| 3) <\| …` | *(lost in the doc)* |
| `(Tuple <\| 3) <\| …` | *(lost in the doc)* |
| `ArrowOf <\| (Int, Small)` around "add 1", on 2 and on 20 | *(lost in the doc)* |

Not yet in the interpreter: requests other than `Fail`, an input that carries its shape, and a check that a definition uses its own name only on smaller parts.

**In Lean.** `lean/Core.lean` states the core and was checked by Lean 4.36.0 on 4 December 2026 with no errors. Each type is given a meaning as a Lean type and each term as a Lean value, so an equation is the theorem that both sides mean the same value.

- The typed model is in the folder model/ under `lean/`, built with `lake build` under Lean 4.36.0, last checked on 5 December 2026. It has no comments; what each theorem states is this table.
- `Core.lean`, 242 lines, 16 theorems: the grammar and the core's rules. Taking a built value of a recursive sum apart, which B needs on such a value, is the term form `out` with the theorem `out_sup`.
- `Laws.lean`, 88 lines: the two type laws as pairs of core functions that undo each other.
- `Examples.lean`, 145 lines: programs written in the core that Lean accepts. A list and `Sum` over it; `Tagged`; `Same`; `Tuple` computed from a number, with a 2-tuple and a 3-tuple accepted; a function of a record that holds a type.

| Spec | Theorem in `Core.lean` | Axioms |
|---|---|---|
| S | `S` | none |
| D, no self-reference | `D`, and with S: `S_D`, `S_D_pair` | none |
| D, with self-reference, on a built value | `D_rec`; for a type, `D_rec_type` | none |
| D has exactly one solution under R1 | `D_rec_unique`; for a type, `D_rec_type_unique` | function extensionality |
| B | `B_first`, `B_second` | none |
| E | `E` | none |
| Filling a type slot | `fill_type` | none |
| A type by cases, at a case | `cases_first` | none |
| Consistency | `consistent` | none |
| `Type` is not in `Type` | by construction: a type expression meaning `Type` cannot be stated |  |

- Readings the code takes. A product of several columns is a pair whose second part is the rest. A recursive sum is given by its columns and, for each choice of columns, the places where it mentions itself. A record that holds a type is a type slot followed by value slots. A definition that refers to itself is written as its step: what it gives for the columns of a built value and for its own results on the smaller parts.
- Not in Lean: that a written definition which uses its own name only on smaller parts can always be put in that step form. That is the checker's job and belongs to elaboration. Also not in Lean: S with literal substitution, and layers 2 to 4.

### Core

The core has one way to write each thing. Its equations are running rules only: the left side computes to the right side. An equation that says two spellings mean the same is not core; it marks a spelling the core does not have, and it lives in section 2.

**Terms**

```
x                     a name
p |> body             a function; p is a name or a product of names
{ f, g }              a function of a sum: a function for each case, in the sum's order
f <| v                application
(u, v)      ()        a product; the empty product
{}                    the empty sum
p = v |> body         a definition: v is named in body, and may use its own name
```

Six elements write all of it: a name, `|>`, `<|`, `( , )`, `{ , }` and `=`. The core has no colon. A term does not say what its slots hold; that is a relation between a term and a type, which the checker establishes. A sum's cases are told apart by their order, so the first function of a block is for the first case.

The colon's two uses are not core, and they are separate things:

- `x: T` tells the checker what a slot holds. It is an annotation, and belongs to elaboration.
- `A: x` names a case instead of counting to it. It is another spelling, and belongs to sugar.

with types, and definitions that may refer to themselves. A product has no items or several, never one. A function takes one value, which may be a product. A case is built by applying its name: `Num <| 7`.

**Running rules**

Two rules run a program:

```
D   p = v |> body           ≡  body, with the parts of v for the names in p;
                               inside v, those names still stand for v
B   { f, g } <| (K <| u)    ≡  the function at K's position, applied to u
```

Two relate forms:

```
S   (p |> body) <| v        ≡  p = v |> body      when v does not use p's names
E   x |> f <| x             ≡  f
```

S is "the two arrows meet": an open slot filled on the spot is a definition. But `=` is more than the meeting. In `(x |> body) <| v` the name is visible in `body` only; in `x = v |> body` it is visible in `v` as well. That is self-reference, and it cannot be written with the arrows alone in a way that finishes. D is therefore a fixed-point equation, and R1 below is what gives it exactly one solution. Other languages mark this with a word such as `rec`; here it is what `=` means.

B chooses and D substitutes; every application of a written function is S and then D. E says a function is nothing more than what it does when applied.

In `lean/Core.lean` the theorems `C1` and `C2` are S followed by D without self-reference, `C3` is B, `C4` is E, and `fold` with `R1` is D with self-reference.

**Every step finishes**

A program reaches its result, or its next request, in finitely many steps. A definition may refer to itself in two cases only:

```
R1  an argument gets smaller       Sum = { [] |> 0, [head, ...tail] |> head + Sum[tail] }
R2  a request stands between       Chat = () |Read, Print> { line = Read[] |> Print[line] |> Chat[] }
```

Anything else is a compile-time error: `Forever = (n: Int) |> Forever[n + 1]` neither finishes nor asks. Under R2 a run may go on without end, as a stream does, but each turn of it ends by handing a request out, and whoever answers decides whether there is another. Counting an `Int` down to 0 is not R1, since nothing says it started above 0; it is written over a `Nat`, or with a test that it is positive.

**One universe**

`Type` is the only universe that is written. `A: Type` says that `A` is a type; `Type` is not itself a member of `Type`.

```
Same = (A: Type) |> (x: A) |> x                      a slot that holds a type
List = (T: Type) |> { Nil: (), Cons: (T, List[T]) }  a function from types to types
Pick = { Even: () |> Nat, Odd: () |> List[Nat] }     a type computed from a value
Tagged = (p: Parity, value: Pick[p])                 a column's type from an earlier column
Eq = (T: Type, eq: ((T, T) |> Coin))                 a record that holds a type
```

Refused, each at compile time:

```
Same[A = Type, Int]              Type as a slot's value
[Int, Text]                      types stored in data
Eq: Type = (T: Type, ...)        a record that holds a type is not a Type; its signature is left out
List[Eq]
(f: ((A: Type) |> (x: A) |> A)) |> (f[1], f["a"])   an argument that must stay generic inside
```

This is what keeps "every step finishes" true: with `Type` a member of itself, programs that never finish can be written.

**Stages are not a product**

```
Add   = (a: Int, b: Int) |> a + b          takes a pair
AddTo = (a: Int) |> (b: Int) |> a + b      takes a, gives a function

Add <| (1, 2)        3
AddTo <| 1 <| 2      3
AddTo <| 1           a function waiting for b
Add <| 1             an error: expected (Int, Int)
```

(A × B) → C ≅ A → (B → C) relates two types; it is not an equation between programs, like the law for sums below. Every arrow may carry a row, so a stage is a place where something can happen: `(a) |Print> (b) |> body` prints before `b` is given, and no function of a pair does that. Partial application is therefore written: in stages, or as `b |> Add <| (1, b)`.

**Two laws that relate types, not programs**

```
(A × B) → C  ≅  A → (B → C)
(A + B) → C  ≅  (A → C) × (B → C)
```

### Effects, defined in the core

K1 and E3 are definitions: they say which core type a row stands for. E1, E2 and H1 to H3 define performing, sequencing and `<E|` as core functions over that sum. E4, M1 and M2 are theorems about them.

An effect is a sum of requests. Each case carries its columns and `k`, the rest of the run, which waits for the reply and gives `X`, what the run finally gives:

```
Ask: Effect = (X: Type) |> { Ask: (n: Nat, k: ((r: Nat) |> X)) }
```

```
K1  Effect                  ≡  (X: Type) |> Type, a sum whose cases end in k: ((r: R) |> X)

E1  Op[u]                   ≡  Op[u, k = (r |> r)]
E2  x = Op[u, k] |> rest    ≡  Op[u, w |> (x = k[w] |> rest)]
E3  (a) |E> b               ≡  (a) |> { b, E's cases with X = this sum }
E4  |>                      ≡  |E> with no cases in E
E5  x = c |> x              ≡  c
E6  y = (x = c |> f) |> g   ≡  x = c |> (y = f |> g)

M1  <|                      ≡  <E| with no cases in E
M2  (x: T |E> body) <| v    ≡  x: T = v |E> body

H1  h <E| v                 ≡  h <| v                       v finished
H2  h <E| Op[u, k]          ≡  h <| Op[u, w |> h <E| k[w]]   Op in E
H3  h <E| Op[u, k]          ≡  Op[u, w |> h <E| k[w]]        Op not in E
```

E5 and E6 say that a chain of steps has one meaning: ending with "and give that back" changes nothing, and steps may be grouped either way. They were found while proving the layer; without them `a |> b |> c` could be read two ways. They are the only two that need induction on the run. The others are one use of D and B.

There are two slots and each arrow fills its own. `|>` leaves a value open and `<|` fills it; `|E>` leaves the answers to E open and `<E|` fills them. M2 is the central equation with a row: filling the value leaves the row open. H3 passes on a request the handler does not answer, with the handler still inside `k`. So a row cancels: for `c: () |E, F> B`, `h <E| c` is `() |F> C`. M1 follows from H1, since a run with no requests is finished.

K1 keeps the shape of a case fixed, columns and then `k`, so that the sum in E3 is well-founded: it is the form a proof assistant accepts as an inductive type.

The sum in E3 is read with R2: between two requests a run is finite, and the chain of requests may be endless. A run is a tree of requests whose depth is not bounded, with a finite piece of core program at every node.

**In Lean.** `lean/Effects.lean`, 172 lines, built on `Core.lean`. A run is the core's recursive sum with columns "a result, or a request" and one smaller part for each reply.

| Spec | In `Effects.lean` | Axioms |
|---|---|---|
| K1, E3 | `Run`, and `runTy` as a core type expression |  |
| E1 | `Run.E1` | none |
| E2 | `Run.E2`; on a finished run, `Run.D_done` | none |
| E4, M1 | `Run.E4_out_done`, `Run.E4_done_out`: a run with no requests and its result convert both ways | function extensionality, one direction |
| M2 | S of the core, since `\|E>` is `\|>` into a run |  |
| H1 | `Run.H1` | none |
| H2 | `Run.H2`; with a rest of the row, `Run.H2_in` | none |
| H3 | `Run.H3` | none |
| F1 | `Run.orElse`, with `Run.F1_holds` and `Run.F1_fails` | none |
| E5, E6 | `Run.bind_done`, `Run.bind_assoc` | function extensionality |

Finishing, asking and handling are also given as core terms, `doneT`, `askT` and `handleT`, whose meanings are the functions the theorems are about. So they are defined in the core, not beside it. Sequencing is handling with "ask again" for every request.

Not in Lean: runs that never end (R2), T1, and sequencing as a core term of its own.

**Tests**

```
x: T     on a known x      holds, and x is a T from here; or fails
a == b                     holds, or fails
```

**A function is a type.** On a known value the colon applies a function and keeps the value:

```
T1  x: f     on a known x   ≡  _ = f <| x |> x
```

So every function is a type: the values on which it does not fail. For a test, which gives back what it tested, T1 is `f <| x` itself. `Small = (n: Int) |Fail> (n < 10) |> n` is the type of small integers, and `x: Small` holds or fails.

The colon has two uses. Before a value exists, `x: T` on a slot classifies and is checked at compile time. On a known value it is T1. Where the compiler can see that `x` is already a `T`, T1 costs nothing; where it cannot, the test runs and the arrow around it names `Fail`.

`Type` is then the functions whose members the compiler can decide without running them: the prelude types and the sums, products and arrows built from them.

`Fail` is an effect whose request is never answered, `Fail: (k: ((r: {}) |> X))`. A test is a function that performs it, and "otherwise" is its handler:

```
F1  { A } |> { B } <| v     ≡  { Fail: (k) |> { B } <| v, r |> r } <Fail| ({ A } <| v)
```

The handler covers the whole of A: a failure anywhere in an arm, in a test, a step or its result, tries what comes next. No place in an arm is privileged. `Fail` therefore always means "not this one"; an error that must not be caught by a later arm is another effect, declared for it. What an arm performed before failing has already happened and is not undone.

### Elaboration

What is fixed by the rest may be left out. These are not equations of the core: they relate what is written to the core program it stands for.

```
I1  f[v]                    ≡  f <| T <| v       when f = (A: Type) |> (x: A) |> … and v: T
I2  x = v                   ≡  x: T = v          when v: T
I3  A  in a header          ≡  A: Type           when A stands after a colon
I4  E  in a header          ≡  E: Effect         when E stands inside an arrow
```

A generic is a stage of its own, a function of a type that gives a function of values. I1 says a stage that the later ones fix is applied for you. `Same[A = Int, 1]` writes that stage by name. In `(A: Type, x: A) |> x` the type is an item of a pair and is always written.

**In Lean.** Nothing yet. On the one track, elaboration is part of the step from the written program to the core term: a colon becomes an application of a map, and what was left out is found by running. It will be stated against the reference interpreter.

`(A: Type, x: A)` is a dependent product: once `x` is given, `A` has one possible value. The core has every slot written; these four say when the writing may be dropped, and inference is the relation from what is written to the core. A slot that nothing fixes must be written, and leaving it out is a compile-time error.

E1: performing is the request with nothing left to do. E2: a step after a request moves into its `k`. Together they give `x = Op[u] |> rest ≡ Op[u, x |> rest]`. E3 is what a row means: T(B) = B + F(T(B)), finished or a request. E4 is E3 with an empty sum, since `{x} ≡ x`. `(n: Nat) |Ask> Nat`, the type of `Ask` used as a function, follows from E1 and E3.

A computation is a sum: finished, or a request carrying the rest. So a handler is a function out of a sum, and it is written as one: arms in braces. `<|` picks an arm once; `<E|` picks an arm at every step. Both sides of the two handler equations were run against each other, with a handler that resumes once and one that resumes twice, and agree.

(A + B) → C ≅ (A → C) × (B → C) relates two types. It is not an equation between programs: `(f, g)` is a pair of functions, and no equation applies a pair to a case.

A step that asks is a `=` whose value the handler supplies. The type of such a computation is T(B) = B + F(T(B)): finished, or a request carrying the rest.

The implementation is held to these. Where it falls short, that is a defect, listed in section 11, and not a question.

## 2. The sugar, by equation

A pattern mirrors how a type is declared: a name, or a case's atom. Nothing that builds a value is read backwards. Every other way of writing a pattern, and every operator, is an abbreviation with an equation of its own. The left side is what is written; the right side is the core it stands for.

**Other spellings of the core.** None of these needs a type to rewrite.

```
(x)                         ≡  x                      parentheses around one thing group
{x}                         ≡  x
f[v]                        ≡  f <| v                 brackets apply
f[u, v]                     ≡  f <| (u, v)
x <| v                      ≡  x = v                  filling a slot from outside is giving it
{ A: (x), B: (y) } |> body  ≡  { A: (x) |> body, B: (y) |> body }
```

The atom's four endings are these spellings side by side: `x: T` a slot, `x: T |> body` left open, `x: T = v` given here, `x: T <| v` filled from outside.

**Writing**

```
a newline between items     ≡  a comma
x |> body                   ≡  (x) |> body
t |> rest     t a test       ≡  (t) |> rest
x: T |> body                ≡  (x: T) |> body
f[u, v]                     ≡  f <| (u, v)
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
a + b      ≡  IntAdd[a, b]         a < b      ≡  Less[a, b]
a - b      ≡  IntSub[a, b]         a > b      ≡  Greater[a, b]
a * b      ≡  IntMul[a, b]         a <= b     ≡  AtMost[a, b]
-3         ≡  the number           a >= b     ≡  AtLeast[a, b]
!t         ≡  Not[() |Fail> t]     a != b     ≡  Differ[a, b]
```

The comparisons fail or give back their left side. `Not` holds exactly when its test fails.

**Text**

```
"a \(x) b"                  ≡  TextJoin[["a ", x, " b"]]
```

**Effects**

```
|>                          ≡  |E> with nothing in E
Op[u] |> rest               ≡  _ = Op[u] |> rest
A: (x) |E> p    in a block   ≡  the row E, for that arm, added to the one around it
|Set> where Set: Type = { P, Q }   ≡  |P, Q>
```

**Definitions**

```
F: (T) = v                  ≡  F = v, checked against T
a file                      ≡  the product of its definitions
```

Both sides of the list, text, operator, case and arm equations were run against each other and give the same results.

**In Lean.** `lean/Sugar.lean`, 100 lines, built on `Effects.lean`. The sugar equations are of three kinds, and only the third asks for proof.

- Spelling only: `(x)`, `{x}`, brackets, a newline for a comma, `A: x` for `A: (x)`. Both sides are the same term, so these belong to the parser and Lean has nothing to say about them.
- Already rules of the core or of effects: `x <| v ≡ x = v` is S; `F = { arms } ≡ F = e |> { arms } <| e` is E; `{ A } |> { B }` is F1.
- Definitions with something to check:

| Sugar | In `Sugar.lean` | Axioms |
|---|---|---|
| `[]`, `[a, b]`, `[a, ...xs]` | `lit`, with `lit_nil`, `lit_cons` | none |
| `[...xs, ...ys] ≡ Append[xs, ys]` | `append`, with `append_nil`, `append_cons`, and `append_lit`: joining two written lists is the written list of both | none |
| `[] \|> p`, `[x, ...rest] \|> p` | *(lost in the doc)* | |
| `0 \|> p ≡ n \|> (n == 0) \|> p` | *(lost in the doc)* | |
| `A: (x) = A[u] \|> p ≡ x = u \|> p`, and failing on another case | *(lost in the doc)* | |
| arms tried in order are a block | `arms_in_order` | function extensionality |
| `{ A: (x), B: (y) } \|> body` | `same_body` | |
| `Op[u] \|> rest ≡ _ = Op[u] \|> rest` | *(lost in the doc)* | |

Not in Lean: operators and text templates, which only name prelude functions; a named case or column as a name for a position; and the nested-case equation, which is `matchFirst` inside `matchFirst`.

What is left when all of this is expanded is the core of section 1: atoms, `=`, the two arrows with their effects, the two brackets, application, cases and `==`.

## 3. The atom

- **`:` says what a slot holds.** `c: Text`. On a name already known it is a test, and on a union it narrows.
- **`=` gives the value here.** `c: Text = TextFirst[cs]`, or `c = TextFirst[cs]` with the type inferred. In a call it names a column: `Same[A = Int, 1]`. Giving a value to a name that already has one is an error that points to `==`.
- **`|>` leaves the slot open.** `c: Text |> body` is a function of `c`.
- **`<|` fills a slot from outside.** `m: Int <| n + 1` is `m: Int = n + 1`.
- **`==` asks whether two values are the same.** It is a comparison, like `<`.

The atom ends before any arrow. So `v: Nat |> v` is a function of a typed `v`, and a function type is grouped:

```
Apply = (k: ((n: Int) |> Int), x: Int) |> k[x]
First: ((xs: List[Int]) |> Int) = { … }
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
- Filled, a case takes a value apart, and fails if it is another case: `Add: (a, b) = e |> a`.
- Lists and literals are matched as they are written: `[] |> 0`, `[x, ...rest] |> x`.
- `{ arms } <| v` feeds a value in, and `{ … } |> { … }` means "otherwise".

A header states what arms share, once. A function with nothing to share is its arms alone, as `Eval` is.

## 6. Effects

An effect is a third part of a function type, beside what goes in and what comes out. It sits inside the arrow: `(a) |E> b`. `|>` is the same arrow with nothing inside.

**An effect is taken in through an arrow before it is used.** To perform an operation, or to call a function that performs one, an arrow around the call names it. Inside an arrow with nothing in it only pure functions can be called. A function that does not cover its input names `Fail`. Leaving either out is a compile-time error at the line that needs it.

Every arrow is the same kind of thing, on a definition, on an arm or on a function written inline. A row covers everything to its right, and an inner arrow adds to the ones around it. In `Eval` above, the `Num` arm is pure and says so by saying nothing.

**Handlers.** A handler interprets T(B) = B + F(T(B)): one arm for each operation and one for the finished value, which is B itself and so has no label. It is a block of arms like any function out of a sum.

```
Lookup: Effect = (X: Type) |> { Lookup: (name: Text, k: ((r: Int) |> X)) }
Minus = (x: Int, y: Int) |Fail> (x >= y) |> x - y
Env = {
  Lookup: (name, k) |> k[TextLength[name]]
  v: Int |> v
}
Run = (e: Expr) |Fail> Env <Lookup| Eval[e]
```

An effect with several operations is one sum, and its name stands for all of them in a row:

```
Co: Effect = (X: Type) |> {
  Yield: (k: (() |> X))
  Say: (line: Text, k: (() |> X))
  Spawn: (task: Task, k: (() |> X))
}
Task: Type = (name: Text, run: (() |Co> ()))
```

By E3 a computation can also be taken apart without `<E|`, one step at a time, as the sum it is. Here `k` gives a computation that may ask again, so its row is written:

```
Steps = {
  (name, Yield: (k: (() |Co> ()))) |> Paused[Task[name, k]]
  (name, Say: (line, k: (() |Co> ()))) |> Said[line, Task[name, k]]
  (_, v: ()) |> Done[]
}
```

`h <E| c` runs `c` under `h`, which answers `E`. Handling is deep: `k` resumes the rest of `c` under the same handler. `Run` answers `Lookup`, so only `Fail` is left on its arrow.

An effect generic has the kind `Effect`. A pure function fits wherever an effectful one is expected, so `Map` is written once and there is no function colouring:

```
Map: ((A: Type, E: Effect, B: Type)
  |> (f: ((A) |E> B), xs: List[A])
  |E> List[B]) = { … }
```

Calls to operations are written bare. Products evaluate left to right, which fixes where a computation pauses.

## 7. Tests

The language has no Booleans. A test holds or fails.

- A comparison: `(a == b)`, `(n < lo)`.
- A colon on a known name: `x: Int |> x + 1`.
- A filled case: `Add: (a, b) = e`.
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

Every example in this document was checked and run. `Run` on `Sub[Add[Num[7], Var["abc"]], Num[2]]` gives 8.

## 10. Principles

- **The equations are the constraint.** A construct that breaks one is wrong, or is written down as an exception.
- **Errors at compile time.** Coverage, effects, narrowing and rebinding are checked before anything runs, and an error names the fix.
- **No keywords.** Meaning comes from the atom, the arrows and the brackets.
- **Few brackets.** Precedence was chosen by counting what each choice costs in the real programs.
- **A signature describes; it never changes what a body means.**

- **No compatibility with earlier syntax, under any circumstances.** When a form changes, the old one stops being read. Nothing is kept to ease a transition.

## 11. Where the implementation falls short

The equations decide these, and each is a defect until it is fixed. Found on 4 December 2026 by running both sides of the equations:

- **Filling with a product is not applying.** `f <| (u, v) ≡ f[u, v]` does not hold: `Plus <| (1, 2)` and `Plus[(1, 2)]` are refused with "expected Int, got (Int, Int)", while `Plus[1, 2]` gives 3. The implementation counts arguments; the equations say a function takes one product. For the same reason a `k` that waits for `()` is called `k[]`.
- **A handler cannot be filled once.** H1 holds for a block written in place, but a named handler is refused after `<|`, and named handlers are inlined where they are used.
- **"Otherwise" on a handler.** `{ A } |> { B }` is not accepted before `<E|`.
- **An effect is not yet a type.** The declaration is read for its operations only. `Ask[Nat]`, the sum E3 speaks of, cannot be written as a type, and `X` is not checked beyond its place in `k`.
- **A request's `k` written in place.** In `Ask[One, w |> x = f[w] |> g[x]]` the `=` is read as naming a column. Naming the function first works.

- **I3 and I4 are not implemented.** A generic's `: Type` or `: Effect` must be written, and so must `: Effect` on a declaration.
- **Stages are merged.** A header in stages is treated as one product, so `AddTo <| 1` alone is refused, and `(A: Type, x: A) |> x` without a signature is refused too.
- **M2 with the row written.** `Next <Ask| { x = One |Ask> Ask[x] }` is refused: the arm's row is counted on the definition although the handler answers it. With `|>` in its place both sides give 2.

- **F1 is not what runs.** A failure in an arm's result goes outward today and only a failure before the last arrow tries the next arm: with `Small = (n: Int) |Fail> (n < 10) |> n`, `{ n |Fail> (n > 0) |> Small[n] } |> { n |> 0 }` on 50 fails, where F1 gives 0.

- **R1 and R2 are not checked.** Any definition may refer to itself. `Indent` in `json.core` counts an `Int` down and never ends on a negative number.

Run on 4 December 2026, both sides agreeing: E1 (also with `k` by name), E2 under a handler that resumes once and one that resumes twice, E3 on a finished run and on a request, and H1 and H2 against a handler written by hand as a recursive function over the sum.

Fixed in the last round: `Bool` is gone from the prelude, `nat.core`, the examples and the toolchain's tests (`Try` gives a test's result as a `Maybe`, and data that had two states has a named sum); the formatter refuses a case written with brackets; a performed step is a step as an item of a product too; and a named product is taken apart as it is declared, `Todo: (text, state) = old`.

One item was not a defect: a signature's column names are not visible in its arms, because a signature describes and a header binds.

## 12. Open questions

None is left. The last one, handlers that carry state, needs no new equation. By E3 a computation is a sum, so a handler with state is a recursive function over that sum with one more column:

```
Counting = {
  (next, Fresh: (k: ((Int) |Fresh, E> R))) |> Counting[next + 1, () |Fresh, E> k[next]]
  (_, v: R) |> v
}
```

`h <E| c` is the special case with no extra column, where the function passed along is always `h` itself.
