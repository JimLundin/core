# Agents

- `spec/core.md` states the language only: no file names, line counts, theorem names, proof status or dates.
- Examples the interpreter can run go in `core-runs` blocks; `lake test` in `lean/` checks them.
- Equation-to-theorem tables live in the Lean READMEs; keep them current.
- Lean: no `sorry`, no warnings, no comments; Mathlib style and naming. `uv run --project tools/leanstyle leanstyle lean lean/model lean/lint` checks what it can (`--fix` rewrites what it can).
- Python follows the Python profile of JimLundin/standards; its gate must pass at `release` (see the README).
- Push straight to `main`; keep CI green.
