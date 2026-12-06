# Agents

- The project is the specification and the Lean that implements and proves it. Nothing else is kept.
- `spec/core.md` states the language only: no library code (that is `lib/prelude.md`), file names, theorem names, proof status or dates.
- No documentation: no READMEs beyond the root one, no tables, no comments. What a thing means is in its name; what is true of it is a theorem.
- Reduce before adding. A change that adds a term form, a rule or a file says what it removes or why nothing can be. `./budget` holds the line counts; lower a budget when the count drops, and raise one only when asked.
- Examples the interpreter can run go in `core-runs` blocks of the spec or the library; `lake test` in `lean/` checks them.
- Lean: no `sorry`, no warnings, no comments; Mathlib style and naming.
- Push straight to `main`; keep CI green.
