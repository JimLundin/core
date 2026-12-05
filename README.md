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
  Reference.lean     imports every module of the library
  Reference/
    Calculus.lean    written terms: the six elements, Fail, "otherwise", the prelude maps; substitution
    Subst.lean       how lifting and substitution commute
    Interp.lean      one step by the rules; run until nothing more can run; supply an input
    Rules.lean       theorems that the interpreter obeys the equations (D, S, B, E, F1, checks)
    Reduce.lean      the rules as a relation; every interpreter step is one of them
    Confluence.lean  the order in which steps are taken does not matter
    Staging.lean     running early does not change the result
    Effects.lean     requests, sequencing and handlers as core terms; E1–E6, M1, H1–H3, F1
    Tests.lean       programs and what they run to; types as maps
    Parse.lean       reads the spec's core notation
  SpecTest.lean      lake test: runs the spec's examples
  model/             the typed model (Lake package `model`)
    Model.lean       imports every module of the library
    Model/
      Core.lean      the grammar and the core's rules
      Laws.lean      the two type laws as pairs of core functions that undo each other
      Examples.lean  programs written in the core that Lean accepts
      Effects.lean   runs, and failing and "otherwise" over them
      Sugar.lean     lists, patterns, arms, and the other sugar that needs proof
```

The READMEs in `lean/` and `lean/model/` map each equation to the theorem that proves it.

## Building

CI (`.github/workflows/lean.yml`) runs on every push and pull request, once per package, with `leanprover/lean-action`:

- `lake build --wfail`: the build fails on any warning.
- `lake test` in `lean/`: runs every `core-runs` example in `spec/core.md` on the reference interpreter.
- `lake lint`: Lean's built-in linters (`builtinLint = true`).
- `leanchecker`: the kernel checks every declaration again.
- An axiom audit: no theorem may rest on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, so neither `sorry` nor `native_decide` gets through.

A separate `style` job runs `tools/leanstyle`, a small Python checker with no dependencies, over both packages:

```
PYTHONPATH=tools python3 -m leanstyle lean lean/model          # check
PYTHONPATH=tools python3 -m leanstyle --fix lean lean/model    # rewrite `fun x =>` and whitespace
```

It follows the [Mathlib style guide](https://leanprover-community.github.io/contribute/style.html) where a rule can be checked from the text alone, and adds this project's own rules:

| Rule | What it asks |
|---|---|
| `comment` | no comments of any kind, doc comments included: the code and its proofs say what is meant |
| `sorry` | no `sorry` |
| `line-length` | at most 100 characters a line |
| `whitespace` | no tabs, carriage returns or trailing spaces; the file ends in one newline |
| `fun-arrow` | `fun x ↦`, not `fun x =>` or `λ`; a `fun \| ... =>` match keeps `=>` |
| `dollar` | `<\|`, not `$` |
| `cdot` | focus a goal with `·`, not `.` |
| `line-start` | `by` and `:=` end a line; neither starts one |
| `set-option` | no `pp.`, `trace.` or `profiler` options left in |
| `type-name` | `inductive`, `structure` and `class` names are UpperCamelCase |
| `root-imports` | the root module (`Reference.lean`, `Model.lean`) imports every module of its library, so that all of them are built and audited |

The rest of the Mathlib guide (indentation of statements and proofs, where to break a long line, naming) is followed by hand. The checker itself is formatted and linted with `ruff` (configured in `tools/pyproject.toml`), and its tests run with `python3 -m unittest discover -s tests` in `tools/`.

Both lakefiles set `autoImplicit = false`, so every variable is bound where it is used, and turn on the extra linters (`linter.extra`). To run what CI runs, in each package: `lake build --wfail && lake test && lake lint`.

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
