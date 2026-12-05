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
  core.md            the specification: the equations and the syntax
lean/                the reference interpreter (Lake package `reference`)
  Calculus.lean      written terms: the six elements, Fail, "otherwise", the prelude maps; substitution
  Subst.lean         how lifting and substitution commute
  Interp.lean        one step by the rules; run until nothing more can run; supply an input
  Rules.lean         theorems that the interpreter obeys the equations (D, S, B, E, F1, checks)
  Reduce.lean        the rules as a relation; every interpreter step is one of them
  Confluence.lean    the order in which steps are taken does not matter
  Staging.lean       running early does not change the result
  Tests.lean         programs and what they run to; types as maps
  Parse.lean         reads the spec's core notation
  SpecTest.lean      lake test: runs the spec's examples
  model/             the typed model (Lake package `model`)
    Core.lean        the grammar and the core's rules
    Laws.lean        the two type laws as pairs of core functions that undo each other
    Examples.lean    programs written in the core that Lean accepts
    Effects.lean     runs, E1–E6, H1–H3, F1
    Sugar.lean       lists, patterns, arms, and the other sugar that needs proof
```

The READMEs in `lean/` and `lean/model/` map each equation to the theorem that proves it.

## Building

CI (`.github/workflows/lean.yml`) builds both packages on every push and pull request, and fails on any warning or `sorry`. It then runs `lake test` in `lean/`, which runs every `core-runs` example in `spec/core.md` on the reference interpreter.

Each Lean package pins its Lean version in `lean-toolchain`.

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

The Lean interpreter in `lean/` is the reference: it is small and slow, and it is the one that gets proved. A faster implementation is a later task; it will be checked against this one on the same core terms.
