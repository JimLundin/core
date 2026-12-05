# Core

A language defined by equations. See `README.md` for the layout.

## Where things go

- `spec/core.md` states the language: its equations and its syntax. It says nothing about the implementation or the proofs: no file names, line counts, theorem names, proof status or dates. Anything that will go out of date belongs elsewhere.
- `lean/README.md` and `lean/model/README.md` map equations to theorems and record what is proved and what is not. Update them when a theorem is added, renamed or removed. Do not record line counts.
- Code blocks in the spec fenced as `core-defs` and `core-runs` are run by `lake test` in `lean/`, on the reference interpreter. An example the interpreter can run belongs in such a block, so it is checked; keep those blocks in plain core notation.
- `docs/implementation-gaps.md` lists where the OCaml implementation disagrees with the spec.

## Lean

- Two Lake packages: `lean/` (the reference interpreter) and `lean/model/` (the typed model). Build each with `lake build` from its own directory.
- No `sorry`, and no warnings: CI builds with `--wfail`.
- The Lean files carry no comments; the READMEs say what each theorem states.
- Every new axiom a theorem depends on is recorded in the README tables.

## Writing

- No compatibility with earlier syntax: when a form changes, the spec and the examples change with it.

## Workflow

- Early, fast-moving stage: commit and push straight to `main`. CI must stay green.
