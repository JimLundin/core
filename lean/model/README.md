# Typed model

Meanings given directly in Lean. Each type is given a Lean type as its meaning and each term a Lean value, so an equation is the theorem that both sides mean the same value. These theorems are about the meanings, not about the reference interpreter in `../` (see "How the model connects" there).

Build with `lake build`. The Lean version is in `lean-toolchain`.

| File | Builds on | Holds |
|---|---|---|
| `Model/Core.lean` | | the grammar and the core's rules |
| `Model/Laws.lean` | `Core` | the two type laws as pairs of core functions that undo each other |
| `Model/Examples.lean` | `Core`, `Effects` | programs written in the core that Lean accepts: a list and `Sum` over it, `Tagged`, `Same`, `Tuple` computed from a number, a function of a record that holds a type |
| `Model/Effects.lean` | `Core` | runs, and failing and "otherwise" over them |
| `Model/Sugar.lean` | `Effects` | the sugar equations that need proof |

## Core

| Equation | Theorem in `Model/Core.lean` | Axioms |
|---|---|---|
| S | `den_app_fn_eq_den_bind` | none |
| D, no self-reference | `den_bind`, and with S: `den_app_fn`, `den_app_fnProd_pair` | none |
| D, with self-reference, on a built value | `den_app_fold_sup`; for a type, `den_at_fold_sup` | none |
| D has exactly one solution under R1 | `den_fold_unique`; for a type, `den_typeFold_unique` | function extensionality |
| B | `den_app_fnSum_left`, `den_app_fnSum_right` | none |
| E | `den_eta` | none |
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

The effect equations are stated and proved about the reference interpreter, in `../Reference/Effects.lean`, and no longer here. What stays is what the sugar and the examples are built on:

| Definition | In `Model/Effects.lean` |
|---|---|
| K1, E3 | `Run`, and `runTy` as a core type expression |
| finishing, performing, handling, sequencing | `Run.done`, `Run.ask`, `Run.perform`, `Run.handle`, `Run.bind` |
| `Fail` and "otherwise" | `Run.Failing`, `Run.fail`, `Run.orElse`, with `Run.orElse_fail` (function extensionality), which `Model/Sugar.lean` uses |

Finishing, asking and handling are also given as core terms of the typed core, `doneT`, `askT` and `handleT`, so a run is a term of the typed core. That part waits for the proof that a residual with every shape check decided is a term of the typed core.

Not stated here: runs that never end (R2) and T1.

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
