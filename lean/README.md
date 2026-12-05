# Reference interpreter

The Lean reference for Core. It runs written core terms by the rules D, S, B and E of `../spec/core.md`. It is small and slow, and it is what gets proved.

Build with `lake build`. The Lean version is in `lean-toolchain`.

| File | Holds |
|---|---|
| `Reference/Calculus.lean` | written terms: the six elements, `Fail`, "otherwise", and the prelude maps; substitution |
| `Reference/Interp.lean` | one step by the rules; run until nothing more can run; supply an input |
| `Reference/Rules.lean` | theorems that the interpreter obeys the equations |
| `Reference/Staging.lean` | the first part of the proof that running before all input is there does not change the result |
| `Reference/Reduce.lean` | the rules as a relation, one clause per rule, and the proof that every step of the interpreter is one of them |
| `Reference/Tests.lean` | programs and what they run to, checked by Lean when it builds |
| `Reference/Parse.lean` | reads the core notation of the spec into terms |
| `SpecTest.lean` | `lake test`: runs every example in `../spec/core.md` |

## The spec's examples

`lake test` reads `../spec/core.md`, loads every block fenced as `core-defs`, and runs each line of every `core-runs` block on this interpreter. A line `t ⇒ r` passes when `t` and `r` run to the same term. Each side is run for at most 100000 steps; a side that can still step after that fails the line as "did not finish" instead of being compared. `Raw.runFinished` is the run that tells the two apart, and `runFinished_run` in `Reference/Rules.lean` shows that when it finishes it gives what `Raw.run` gives, and that nothing more can run. `fails` stands for failing, `input` for an input not yet supplied, and `then input = v` supplies `v` to the residual of the line above. The notation it reads is the core's: names, `|>`, `<|`, `( , )`, `{ , }`, `x = v |> body` and integers, with the prelude maps `Int`, `Unit`, `Less`, `IntAdd`, `First` and `Second`.

A definition that uses its own name becomes a `define` of itself; any other is put in place where it is used.

A function applied outside what it accepts fails; nothing gets stuck. The only reason a term stops running is that it waits for input. A definition that uses its own name is one form, as D says.

## The track, and what is shown about it

| Arrow | What has to hold | Status |
|---|---|---|
| 1 to 2 | each sugar rule keeps the meaning | proved in `model/Model/Sugar.lean` |
| 2 to 3 | running early does not change the final result | checked on examples; not proved |
| 2 to 3 | when every shape check is decided, the residual is a term of the typed core | not proved |
| stage 3 | a term of the typed core cannot get stuck and always finishes | proved in `model/Model/Core.lean` |
| 3 to 4 | the interpreter gives the value the typed core term means | checked on examples; not proved |

A term of the typed core (`model/Model/Core.lean`) is a stage-3 program in which every shape check was decided. A check that was left behind is a run with `Fail`, as in `model/Model/Effects.lean`.

## The equations, in `Reference/Rules.lean`

| Equation | Theorem |
|---|---|
| D | `D`: a definition steps to its body with the definition for its name |
| S | `S`, `S_pair`: a function applied to a value steps to its body with the value for the name |
| B | `B_first`, `B_second` |
| E | `E`, by way of `lift_subst` |
| F1 | `F1_fail`, `F1_value` |
| a check | `check_int`, `check_int_fails` |

`Reference/Reduce.lean` gives the rules as the relation `Red`, and `step_sound` shows that every step of the interpreter is one of its clauses.

## Running early, in `Reference/Staging.lean`

The statement: run, supply an input, run again equals supply the input, then run. It has two parts, and the first is done.

- Proved: each rule gives the same term whether an input is supplied before the rule is used or after. `supply_S`, `supply_D` and `supply_B_first` state it per rule. Underneath is `subst_subst_closed`: supplying a value and filling a slot can be done in either order.
- Not proved: that when several steps are possible, the order in which they are taken does not matter.

## Not yet in the interpreter

- Requests other than `Fail`.
- An input that carries its shape.
- A check that a definition uses its own name only on smaller parts (R1).

## How the model connects

`model/` holds the earlier proofs: the typed core, the two type laws, effects and sugar. They are about meanings given directly in Lean, not about this interpreter. Today the two are linked only by agreement on examples. The model stays for two reasons. Its theorems (E1 to E6, H1 to H3, the list laws) are the statements to prove next about the interpreter. It is also the only place where "a program whose shape checks are all decided always finishes" is proved. Each part of it can go once its theorems are stated on the interpreter.
