# Agents

- `spec/core.md` states the language only: no file names, line counts, theorem names, proof status or dates.
- Examples the interpreter can run go in `core-runs` blocks; `lake test` in `lean/` checks them.
- Equation-to-theorem tables live in the Lean READMEs; keep them current.
- Lean: no `sorry`, no warnings, no comments; Mathlib style. `PYTHONPATH=tools python3 -m leanstyle lean lean/model` checks what it can (`--fix` rewrites what it can).
- Push straight to `main`; keep CI green.
