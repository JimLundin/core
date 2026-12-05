# Reference interpreter

The Lean reference for Core. It stands alone, and other implementations are checked against it. See section 1 of `../spec/core.md`, under "One track".

| File | Holds |
|---|---|
| `Calculus.lean` | written terms: the six elements, `Fail`, "otherwise", and five prelude maps; substitution |
| `Interp.lean` | one step by the rules; run until nothing more can run; supply an input |
| `Rules.lean` | theorems that the interpreter obeys the equations |
| `Staging.lean` | the start of the proof that running before all input is there does not change the result |
| `Reduce.lean` | the rules as a relation, one clause per rule, and the proof that every step of the interpreter is one of them |
| `Tests.lean` | programs and what they run to |

`model/` holds the earlier typed model: meanings given directly in Lean, not tied to this interpreter. Its theorems are the next statements to prove about the interpreter.

Build with `lake build` (Lean 4.36.0).
