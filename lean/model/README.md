# Typed model

Meanings given directly in Lean. Each type is given a Lean type as its meaning and each term a Lean value, so an equation is the theorem that both sides mean the same value. These theorems are about the meanings, not about the reference interpreter in `../` (see "How the model connects" there).

Build with `lake build`. The Lean version is in `lean-toolchain`.

| File | Builds on | Holds |
|---|---|---|
| `Model/Core.lean` | | the grammar and the core's rules |
| `Model/Laws.lean` | `Core` | the two type laws as pairs of core functions that undo each other |
| `Model/Examples.lean` | `Core`, `Effects` | programs written in the core that Lean accepts: a list and `Sum` over it, `Tagged`, `Same`, `Tuple` computed from a number, a function of a record that holds a type |
| `Model/Effects.lean` | `Core` | runs, and the effect equations |
| `Model/Sugar.lean` | `Effects` | the sugar equations that need proof |

## Core

| Equation | Theorem in `Model/Core.lean` | Axioms |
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
| `Type` is not in `Type` | by construction: a type expression meaning `Type` cannot be stated | |

Taking a built value of a recursive sum apart, which B needs on such a value, is the term form `out` with the theorem `out_sup`.

Readings the code takes:

- A product of several columns is a pair whose second part is the rest.
- A recursive sum is given by its columns and, for each choice of columns, the places where it mentions itself.
- A record that holds a type is a type slot followed by value slots.
- A definition that refers to itself is written as its step: what it gives for the columns of a built value and for its own results on the smaller parts.

Not stated here: that a written definition which uses its own name only on smaller parts can always be put in that step form (that is the checker's job, and belongs to elaboration); S with literal substitution; layers 2 to 4.

## Effects

A run is the core's recursive sum with columns "a result, or a request" and one smaller part for each reply.

| Equation | In `Model/Effects.lean` | Axioms |
|---|---|---|
| K1, E3 | `Run`, and `runTy` as a core type expression | |
| E1 | `Run.E1` | none |
| E2 | `Run.E2`; on a finished run, `Run.D_done` | none |
| E4, M1 | `Run.E4_out_done`, `Run.E4_done_out`: a run with no requests and its result convert both ways | function extensionality, one direction |
| M2 | S of the core, since `\|E>` is `\|>` into a run | |
| H1 | `Run.H1` | none |
| H2 | `Run.H2`; with a rest of the row, `Run.H2_in` | none |
| H3 | `Run.H3` | none |
| F1 | `Run.orElse`, with `Run.F1_holds` and `Run.F1_fails` | none |
| E5, E6 | `Run.bind_done`, `Run.bind_assoc` | function extensionality |

Finishing, asking and handling are also given as core terms, `doneT`, `askT` and `handleT`, whose meanings are the functions the theorems are about. So they are defined in the core, not beside it. Sequencing is handling with "ask again" for every request.

Not stated here: runs that never end (R2), T1, and sequencing as a core term of its own.

## Sugar

The sugar equations are of three kinds, and only the third asks for proof.

- Spelling only: `(x)`, `{x}`, brackets, a newline for a comma, `A: x` for `A: (x)`. Both sides are the same term, so these belong to the parser.
- Already rules of the core or of effects: `x <| v ≡ x = v` is S; `F = { arms } ≡ F = e |> { arms } <| e` is E; `{ A } |> { B }` is F1.
- Definitions with something to check:

| Sugar | In `Model/Sugar.lean` |
|---|---|
| `[]`, `[a, b]`, `[a, ...xs]` | `lit`, with `lit_nil`, `lit_cons` |
| `[...xs, ...ys] ≡ Append[xs, ys]` | `append`, with `append_nil`, `append_cons`, and `append_lit`: joining two written lists is the written list of both |
| `[] \|> p`, `[x, ...rest] \|> p` | `listCase`, with `listCase_nil`, `listCase_cons` |
| `0 \|> p ≡ n \|> (n == 0) \|> p` | `whenEq`, with `whenEq_same`, `whenEq_other` |
| `A: (x) = A[u] \|> p ≡ x = u \|> p`, and failing on another case | `matchFirst`, `matchSecond`, with `_same` and `_other` for each |
| arms tried in order are a block | `arms_in_order` (function extensionality) |
| `{ A: (x), B: (y) } \|> body` | `same_body` |
| `Op[u] \|> rest ≡ _ = Op[u] \|> rest` | `andThen`, with `andThen_done` |

Not stated here: operators and text templates, which only name prelude functions; an arm that answers an operation without naming `k`, which is the arm with `k` applied to its answer; a named case or column as a name for a position; and the nested-case equation, which is `matchFirst` inside `matchFirst`.
