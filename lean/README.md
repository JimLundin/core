# Reference interpreter

The Lean reference for Core. It runs written core terms by the rules D, S, B and E of `../spec/core.md`. It is small and slow, and it is what gets proved.

Build with `lake build`. The Lean version is in `lean-toolchain`.

| File | Holds |
|---|---|
| `Reference/Calculus.lean` | written terms: the six elements, `Fail` for an application outside what a function accepts, integer literals, the prelude's given maps, the host's operations, the replies to input and the continuation that waits for one; substitution of names and of replies |
| `Reference/Subst.lean` | how lifting and substitution commute, for names and for replies |
| `Reference/Interp.lean` | what each prelude map gives; one step by the rules, holding back a definition that needs R2 inside a request's `k`; run until nothing more can run; answer an input request |
| `Reference/Rules.lean` | theorems that the interpreter obeys the equations |
| `Reference/Reduce.lean` | the rules as a relation, one clause per rule, and the proof that every step of the interpreter is one of them |
| `Reference/Confluence.lean` | the proof that the order in which steps are taken does not matter |
| `Reference/Staging.lean` | the proof that running before a request is answered does not change the result |
| `Reference/Effects.lean` | requests as data: finishing, performing, sequencing and handling as core terms, and the equations they obey |
| `Reference/Recursion.lean` | the uses of a definition's own name, and whether they get smaller (R1) or have a request between (R2) |
| `Reference/Check.lean` | the check a term passes before it runs: every definition that uses its own name obeys R1 or R2 |
| `Reference/Host.lean` | the host: it answers input from a list, `Print` by keeping the line's bytes, and `Read` and `Write` with the bytes of files it holds, and runs a program until it finishes or asks for what it has no answer to |
| `Reference/Tests.lean` | programs and what they run to, checked by Lean when it builds |
| `Reference/Parse.lean` | reads the core notation of the spec into terms |
| `SpecTest.lean` | `lake test`: runs every example in `../spec/core.md` |

## The spec's examples

`lake test` reads `../spec/core.md`, loads every block fenced as `core-defs`, and runs each line of every `core-runs` block on this interpreter. A line `t ⇒ r` passes when `t` and `r` run to the same term. Each side is run for at most 100000 steps; a side that can still step after that fails the line as "did not finish" instead of being compared. `Raw.runFinished` is the run that tells the two apart, and `runFinished_run` in `Reference/Rules.lean` shows that when it finishes it gives what `Raw.run` gives, and that nothing more can run. `fails` stands for failing, `refused` for a term the check of R1 and R2 refuses before it runs, and `then input = v` answers the input request the line above ran to with `v`; a `v` that is not a number is refused, and so is a line above that does not ask for an input. `Input <| Int` is the host's input operation. A line `host t ⇒ r` runs `t` with `Raw.serve`, which answers its requests from what the lines under it give: `input v` for the input requests in order and `file "p" = "t"` for the files at the start, as the UTF-8 bytes of `t`. It passes when the run finishes with `r`, fails as `r` says, or stops at the request `r` when nothing more is given; when every line `prints "l"` under it, in order, gives the UTF-8 bytes of every line printed; and when each file of a `wrote "p" = "t"` ends holding the UTF-8 bytes of that text. The notation it reads is the core's: names, `|>`, `<|`, `( , )`, `{ , }`, `x = v |> body`, integers, texts in double quotes read as the list of their code points, with the given maps of the prelude by their names. The prelude's definitions are `core-defs` of the spec and are loaded with the rest.

A definition that uses its own name becomes a `define` of itself; any other is put in place where it is used. Every definition and every term of a line is checked as below before it runs, and one that fails the check is refused.

A function applied outside what it accepts fails; nothing gets stuck. The only reason a term stops running is that it waits for input.

An input is a request like any other: `Second <| (Input <| Int, k)`, with `Raw.input` the operation `Input <| Int`. Its reply has the operation's reply type, `Atom.int`. When `Raw.input` is paired with a function `fn b`, the pair steps to `fnOf .int (b.hold .int)`: the name `k` binds becomes a reply, `Raw.reply`, which lives apart from the names a function binds and is moved only by `liftReply` and `substReply`; lifting and substitution of names leave it alone. `fnOf` applied to a number or a reply puts it in for the reply, and applied to anything else fails, since it is not an `Int`. A check on a reply's shape is decided at once from that type: `Int` gives the reply back, and anything that needs a pair, a case or `()` fails. Every prelude map other than `Int`, `Unit`, `First` and `Second` is one term, `Raw.op`, with its `Op`. It sees its argument only through `Raw.view`: the integers and replies at the top of it or of its two parts. `Op.eval` decides it from that view, and gives an integer (`IntDiv` and `IntMod` are Lean's `Int.ediv` and `Int.emod`, and fail on a zero divisor), or for a comparison the pair it was given under `First` when it holds and under `Second` when it does not; on anything but two Ints it fails. A map whose argument is two Ints or replies, with a reply among them, waits; anything else is decided at once. `Print <| line`, `Read <| path` and `Write <| (path, bytes)` are held as the pair of the operation, `Raw.host`, and its argument. When the argument is a value and the operation is paired with a function `k`, the pair steps, as the input operation's does, to the operation marked as given its type and `Raw.guarded k`: a function that applies `HostOp.check` to the reply, `Unit` for `Print` and `Write` and `Bytes` for `Read`, before it gives the reply to `k`. The mark keeps the step from being taken twice. `Raw.wrapped` is this step and the input operation's, both. These replies are not atomic, so what depends on one waits for the answer. Integers are Lean's `Int`, which has no bound. `Raw.answer` answers an input request by applying its `k` to the value. A definition that uses its own name is one form, as D says.

A definition is used once its value is a value. Applied to an argument, it is unfolded once the argument is a value whose shape is known: not a name, and not a pair that a function on pairs could not yet take apart. Otherwise a definition whose use sits under a binder would unfold there again and again. A definition whose value and body are values is itself a value: it can be passed as an argument without being unfolded first. A check whose argument holds a definition not yet unfolded does not fail; the definition is unfolded first, as with a reply that is not yet there.

A function on a pair takes it apart once its first part is settled (`Raw.parts`): not a name, a definition, the input operation or an operation of the host not yet marked, nor a pair whose first part is a name, a definition or such an operation of the host; the input operation counts once it is paired with the continuation that waits for its reply. A handler therefore never takes a request's `k` before the reply's type is on it, and the order of steps still does not matter. `step_app_fnPair` and the effect theorems that take a request apart ask for a settled operation.

## The track, and what is shown about it

| Arrow | What has to hold | Status |
|---|---|---|
| 1 to 2 | each sugar rule keeps the meaning | proved in `model/Model/Sugar.lean` |
| 2 to 3 | running early does not change the final result | proved in `Reference/Staging.lean` |
| 2 to 3 | when every shape check is decided, the residual is a term of the typed core | not proved |
| stage 3 | a term of the typed core cannot get stuck and always finishes | proved in `model/Model/Core.lean` |
| 3 to 4 | the interpreter gives the value the typed core term means | checked on examples; not proved |

A term of the typed core (`model/Model/Core.lean`) is a stage-3 program in which every shape check was decided. A check that was left behind is a run with `Fail`, as in `model/Model/Effects.lean`.

## The equations, in `Reference/Rules.lean`

| Equation | Theorem |
|---|---|
| D | `step_define`: a definition whose value is a value steps to its body with the definition for its name |
| S | `step_app_fn`, `step_app_fnPair`: a function applied to a value steps to its body with the value for the name |
| B | `step_app_block_first`, `step_app_block_second` |
| E | `step_app_eta`, by way of `lift_subst` |
| a check | `check_int`, `check_int_fails` |
| the prelude's maps | `prelude_ints`; `prelude_waits` for a reply among Ints |

`Reference/Reduce.lean` gives the rules as the relation `Red`, and `stepIn_sound` and `step_sound` show that every step of the interpreter is one of its clauses. `Red` allows every rule anywhere in a term, including inside a definition and inside a function; the interpreter picks one of those steps. Inside the `k` of a request, `Raw.stepIn true`, it does not unfold a definition that needs R2; that leaves a step out and adds none, so `Red`, confluence and staging are unchanged.

## The order of steps, in `Reference/Confluence.lean`

| Statement | Theorem |
|---|---|
| when a term has run two ways, both results run on to a common term | `confluence` |
| a rule used inside one step after another, all at once | `Par`; `red_par`, `par_reds` relate it to `Red` |
| every term has one result of using every rule it shows at once, and any `Par` step can be continued to it | `Raw.dev`, `par_dev` |
| filling a slot with a value commutes with `Par` | `par_subst`, `par_lift` |
| applying a function commutes with filling a slot and with `Par` | `apply_subst`, `apply_lift`, `par_apply` |
| a prelude map sees only literals and replies, which lifting, substitution and `Par` leave alone, and gives literals or a failure | `view_lift`, `view_subst`, `par_view`, `eval_const` |
| putting in a reply commutes with lifting, substitution and applying a map, and leaves what the rules look at unchanged | `liftReply_substReply_lo`, `substReply_substReply`, `subst_substReply`, `apply_substReply`; `isValue_substReply`, `waits_substReply`, `top_substReply`, `hd_substReply` |
| giving a request's `k` the reply type is a step that commutes with the rest | `Par.wrap`, `wrapped_cases`, `wrapped_lift`, `wrapped_subst`, `wrapped_liftReply`, `wrapped_substReply`, `par_wrapped`, `par_hold`, `par_guarded`, `par_substReply`, `par_parts` |

Failing needs no special order. `(Fail, t)` fails at once whatever `t` does, and every term reached from it can still fail in one step.

## Running early, in `Reference/Staging.lean`

The statement: in any context, run, then go on in the context, gives what going on in the context directly gives. Answering a request is applying its `k` to the reply, and the context is any one in which every rule is still a step, so staging follows from confluence.

| Statement | Theorem |
|---|---|
| in any context in which every rule is still a step, the two ways of running reach results that run on to a common term, whatever the number of steps on each side | `staging` |
| when nothing more can run on either result, they are equal | `staging_normal` |
| a result built only of numbers, `()`, pairs and cases is one on which nothing more can run | `data_normal`, `staging_data` |

## Effects, in `Reference/Effects.lean`

A run is a sum: `First <| v` when it has finished, or `Second <| (o, k)` when it asks, with `o` the operation and its columns and `k` the rest of the run. `finish`, `perform`, `sequence`, `handle` and `handleFirst` are the spec's `Finish`, `Perform`, `Sequence`, `Handle` and `HandleFirst` as terms. They are core terms, so the interpreter runs them with the rules it already has, and `Red`, confluence and staging cover them unchanged. `handleFirst` answers the operations under `First` in a row and passes on those under `Second`. The theorems hold for any values, including ones with free names, which is what a continuation's body has.

| Equation | Theorem |
|---|---|
| K1, E3 | the form of a run: `IsRun` |
| E1 | `red_perform` |
| E2 | `sequence_request`; on a finished run, `sequence_finished`; with `k` a function, `sequence_resume` |
| E4, M1 | `handle_out_finished`, `finish_handle_out`: with `out`, a handler with no request arm, a finished run and its value convert both ways; `handle_out_request`: a request under `out` fails |
| E5 | `sequence_finish` |
| E6 | `sequence_assoc`: both groupings run on to a common term |
| M2 | `step_app_fn` in `Reference/Rules.lean`, since `\|E>` is `\|>` into a run |
| H1 | `handle_finished`, `handleFirst_finished` |
| H2 | `handle_request`, `handleFirst_request_first` |
| H3 | `handleFirst_request_second` |
| F1 | `otherwise_test_holds`, `otherwise_test_fails`, with `test_holds` and `test_fails` |

`IsRun` is a run written out: finished with a value, or a request whose `k` is a function whose body is again a run. E5 and E6 are proved by induction on it. Each step under `k` is a step of `Red` inside a function, so the results are terms, not functions compared at every argument.

The interpreter has no "otherwise" of its own. A comparison gives a case, and `test` is the spec's `Test`: it finishes with the pair when the comparison holds and performs `Fail` when it does not. `otherwise_test_holds` and `otherwise_test_fails` show that `handle` with `otherwise b` gives the pair in the first case and `b` in the second. The term `Fail` is left only for an application outside what a function accepts, a program that is wrong; nothing catches it, and it leaves through applications and pairs at once. `Tests.lean` checks that the terms run as the spec's examples do, including programs that ask for input, are answered before or after running, and decide a reply's shape at once.

## Recursion, in `Reference/Recursion.lean` and `Reference/Check.lean`

`Raw.wellFounded` checks every `define` in a term whose value uses its own name. A place of the argument is a path into it through pairs. Walking the value, each name gets a `Slot`:

- `arg p`: the argument at place `p`. A parameter starts as one, and a pair taken apart gives `p` with `first` or `second` added.
- `part p`: smaller than the argument at `p`. A name bound by an arm of a block applied to an `arg` or a `part` gets one, and so does a `part` applied to a value: in a request `(o, k)`, `k <| w` is the rest of the run.
- `bounded p lo hi`: the argument at `p`, known to be under or over a bound. A name bound by an arm of a block applied to a comparison gets one: the first arm has the bound of the comparison, the second the opposite one. `Holds` passes the first on. The bound is fixed, using no name of the definition, or another place.

Each use of the name is a `Call`. It lists the `Measure`s it makes smaller and can say which places it passes on unchanged. `parts p` holds when the place `p` of the use is a `part` of `p`, or a place below `p`. `down p` holds when the place `p` of the use is `IntSub <| (x, c)` with `c` a positive literal (or `IntAdd` by a negative one) and `x` bounded under at `p`, or `IntDiv <| (x, c)` with `c` a literal of at least 2 and `x` bounded under by a literal of at least 1 (`Bound.lit`); `up p` is the same over a bound. A bound at another place counts only when the use passes that place on unchanged. `ordered` looks for an order of measures in which every use makes one smaller and passes on the places of the ones before it; uses removed by an earlier measure are not looked at again.

A use inside a function `k` of a request `Second <| (o, k)` is `asked`: a request stands between. `Raw.onSmallerParts` is R1: every use, `asked` or not, is ordered. `sequence`, `handle` and `handleFirst` obey it, since each applies `k`, a part of the run, to the reply. `Raw.asksBetween` is R1 or R2: every use that is not `asked` is ordered. `Raw.asksAfterRunning` runs the value first, with the definition's own name left alone, and then asks `asksBetween` of the result; that is how a request reached through `Sequence` and `Perform`, as in `Chat`, is seen. `Raw.wellFounded` accepts a definition when `asksBetween` holds of its value or of its value run. Any other use, including the name passed on without being applied, is refused.

A definition that obeys R2 but not R1 can unfold without end inside a request's `k`, where nothing answers. `Raw.stepIn` therefore unfolds it there only when `onSmallerParts` holds; elsewhere every definition unfolds as before. Answering a request applies `k` to the reply, and the use is then no longer inside a request, so each answer runs one turn.

The check is a syntactic test, not a proof that a run finishes. `Tests.lean` checks it on examples, including a countdown guarded by a test, a count down to another place of the argument, Ackermann's function over `Nat`, and loops that ask before using their own name on the reply, on a pair, or on the argument.

## Not yet in the interpreter

- A check left in a residual, such as `Small` on a reply, is still a check made with `Holds`: when the reply is a number outside it, it fails as a wrong program. Turning a check left for run time into a `Fail` request, as the spec's arrow that names `Fail` says, belongs to elaboration.

## How the model connects

`model/` holds the earlier proofs: the typed core, the two type laws, effects and sugar. They are about meanings given directly in Lean, not about this interpreter. Today the two are linked only by agreement on examples. The effect equations have moved to `Reference/Effects.lean`, and the model no longer states them. The model stays for two reasons. Its sugar theorems (the list laws and the patterns) are the statements to prove next about the interpreter. It is also the only place where "a program whose shape checks are all decided always finishes" is proved. Each part of it can go once its theorems are stated on the interpreter.
