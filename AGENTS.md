# Agents

- The project is the specification and the Lean that implements and proves it. Nothing else is kept.
- `spec/` states the language only, a file to a layer: `core.md`, `effects.md`, `host.md`, `elaboration.md`, `sugar.md`. No library code (that is `lib/prelude.md`), Lean file names, theorem names, proof status or dates.
- `spec/core.md` is written in core notation alone: no colon, no bracket that applies, no operator, no row. What belongs to a later layer goes in that layer's file.
- No documentation: no READMEs beyond the root one, no tables, no comments. What a thing means is in its name; what is true of it is a theorem.
- Reduce before adding. A change that adds a term form, a rule or a file says what it removes or why nothing can be. `lake lint` holds a ceiling on the forms of `Raw` and of `Red`; raise one only when asked.
- Size is counted in forms, rules and theorems, never in lines or characters. Write a name out in full, give each step its own line, and break a line where Mathlib would. Nothing is shortened to save space.
- Examples the interpreter can run go in `core-runs` blocks of the spec or the library; `lake test` in `lean/` checks them.
- Lean: no `sorry`, no warnings, no comments; Mathlib style and naming. `./check` checks what it can of the layout.
- Push straight to `main`; keep CI green.
