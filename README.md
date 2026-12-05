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
    Interp.lean      one step by the rules; run until nothing more can run; answer an input request
    Rules.lean       theorems that the interpreter obeys the equations (D, S, B, E, F1, checks)
    Reduce.lean      the rules as a relation; every interpreter step is one of them
    Confluence.lean  the order in which steps are taken does not matter
    Staging.lean     running early does not change the result
    Effects.lean     requests, sequencing and handlers as core terms; E1–E6, M1, H1–H3, F1
    Host.lean        the host: answers input, print, read and write, and runs a program on it
    Recursion.lean   the uses of a definition's own name: smaller (R1), or a request between (R2)
    Check.lean       the check before a term runs: R1 or R2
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
  lint/              the lint driver of both packages (Lake package `lint`)
tools/
  leanstyle/         the style checker of the Lean sources (a Python project)
```

The READMEs in `lean/` and `lean/model/` map each equation to the theorem that proves it.

## Building

CI (`.github/workflows/ci.yml`) runs on every push and pull request. The `lean` job runs once per package with `leanprover/lean-action`:

- `lake build --wfail`: the build fails on any warning.
- `lake test` in `lean/`: runs every `core-runs` example in `spec/core.md` on the reference interpreter, including host runs checked against given inputs and files and the lines they print and files they write.
- `lake lint`: the lint driver in `lean/lint` runs the environment linters of [Batteries](https://github.com/leanprover-community/batteries) on every declaration of the package: `simpNF`, `unusedArguments`, `synTaut`, `unusedHavesSuffices`, `impossibleInstance`, `nonClassInstance` and `simpComm`. `docBlame`, which asks for a doc comment on every definition, is left out because this project has no comments. Batteries is a dependency of `lean/lint` only; the libraries do not import it.
- `leanchecker`: the kernel checks every declaration again.
- An axiom audit: no theorem may rest on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, so neither `sorry` nor `native_decide` gets through.

Both lakefiles set `autoImplicit = false`, so every variable is bound where it is used, and turn on Lean's extra linters (`linter.extra`). To run what CI runs, in each package: `lake build --wfail && lake test && lake lint`.

Each Lean package pins its Lean version in `lean-toolchain`.

```
cd lean && lake build
cd lean/model && lake build
```

### Style

The Lean sources follow the [Mathlib style guide](https://leanprover-community.github.io/contribute/style.html) and its [naming conventions](https://leanprover-community.github.io/contribute/naming.html): a theorem is named for what it states (`step_app_fn`, `sequence_assoc`), not for the equation it proves; the tables in the Lean READMEs give the equation each one proves.

`tools/leanstyle` checks the rules that can be read from the text alone, and adds this project's own:

| Rule | What it asks |
|---|---|
| `comment` | no comments of any kind, doc comments included: the code and its proofs say what is meant |
| `sorry` | no `sorry` |
| `line-length` | at most 100 characters a line |
| `whitespace` | no tabs, carriage returns or trailing spaces; the file ends in one newline |
| `fun-arrow` | `fun x ↦`, not `fun x =>` or `λ`; a `fun \| ... =>` match keeps `=>` |
| `dollar` | `<\|`, not `$` |
| `cdot` | focus a goal with `·`, not `.` |
| `line-start` | `by`, `:=` and operators such as `=`, `∧` and `→` end a line; none starts one |
| `set-option` | no `pp.`, `trace.` or `profiler` options left in |
| `type-name` | `inductive`, `structure` and `class` names are UpperCamelCase |
| `theorem-name` | theorem names are snake_case: no part of the name after the last dot starts with a capital |
| `root-imports` | a root module (`Reference.lean`, `Model.lean`) imports every module of its library, so that all of them are built and audited |

The rest of the guide (indentation, where to break a long line, naming beyond the case of a name) is followed by hand.

```
uv run --project tools/leanstyle leanstyle lean lean/model lean/lint          # check
uv run --project tools/leanstyle leanstyle --fix lean lean/model lean/lint    # rewrite `fun x =>` and whitespace
```

`tools/leanstyle` is written to the Python profile of [JimLundin/standards](https://github.com/JimLundin/standards): a pure core of data and functions under `core/`, a thin shell that reads and writes the files under `shell/`, ordered collections from `ordered`, and that profile's ruff, basedpyright, import-linter, test and mutation settings in its `pyproject.toml`. The `style` job runs the standards' gate on it at the `release` tier, runs the gate's workflow, link and file-mode checks on the whole repository, and then runs the checker on the Lean packages. The workflow pins the standards' commit in `STANDARDS_COMMIT` and reads the `uv`, Python and `scc` versions from that commit's `tools.env`, so the commit is the only thing to bump. To run the gate locally, with a checkout of the standards at that commit:

```
STANDARDS_LOCAL_TIERS=1 uv run --frozen -q --project ../standards/checks python -I -m checks gate python release tools/leanstyle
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
