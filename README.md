# Core

A programming language defined by equations, in four layers:

1. **Core.** Slots, the two arrows, products, sums, cases, application, recursion.
2. **Effects, defined in the core.** A row is a sum; performing, sequencing and handling are functions over it. Failing is an effect, so tests live here too.
3. **Elaboration.** Fills in what was left out because the rest fixes it.
4. **Sugar.** Notation rewritten into the layers above.

A program is restated downwards (sugar, then elaboration, then effects) until only core is left. Only the core has to be proven sound. The other layers are definitions or theorems over it.

## Layout

```
spec/
  core.md            the specification: "Core: the language as it stands"
lean/                the reference interpreter (Lake package `reference`)
  Calculus.lean      written terms: the six elements, Fail, "otherwise", five prelude maps; substitution
  Interp.lean        one step by the rules; run until nothing more can run; supply an input
  Rules.lean         theorems that the interpreter obeys the equations (D, S, B, E, F1, checks)
  Staging.lean       running early does not change the result (supply_S, supply_D, subst_subst_closed)
  Reduce.lean        the rules as a relation; every interpreter step is one of them
  Tests.lean         programs and what they run to; types as maps
  model/             the typed model (Lake package `model`)
    Core.lean        the grammar and the core's rules, 16 theorems
    Laws.lean        the two type laws as pairs of core functions that undo each other
    Examples.lean    programs written in the core that Lean accepts
    Effects.lean     runs, E1–E6, H1–H3, F1
    Sugar.lean       lists, patterns, arms, and the other sugar that needs proof
```

The tables in `spec/core.md` map each equation to the theorem that proves it.

## Building

Both Lean packages use Lean 4.36.0 (`lean-toolchain`).

```
cd lean && lake build
cd lean/model && lake build
```

## The one track

```
1. written program     sugar, colons, things left out
      | desugar
2. core term           six elements, no types; every check is an application  T <| v
      | run with what is known       rules D, B, S, E
3. residual program    everything that could be decided has been
      | run with more input          the same rules
4. result
```

The Lean interpreter in `lean/` is the reference: it is small and slow, and it is the one that gets proved. A faster implementation is checked against it on the same core terms.
