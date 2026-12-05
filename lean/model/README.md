# Typed model

Meanings given directly in Lean: each type has a Lean type as its meaning and each term a Lean value, so an equation is the theorem that both sides mean the same value. See the "In Lean" tables in `../../spec/core.md` for which theorem proves which equation.

| File | Builds on | Holds |
|---|---|---|
| `Core.lean` | | the grammar and the core's rules, 16 theorems |
| `Laws.lean` | `Core` | the two type laws as pairs of core functions that undo each other |
| `Examples.lean` | `Core` | programs written in the core that Lean accepts |
| `Effects.lean` | `Core` | runs; K1, E1–E6, M1, M2, H1–H3, F1 |
| `Sugar.lean` | `Effects` | lists, patterns, arms, and the other sugar that needs proof |

Build with `lake build` (Lean 4.36.0).
