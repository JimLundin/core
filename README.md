# Core

A programming language defined by equations.

- `spec/` is the specification, a file to a layer: core, effects, host, elaboration, sugar.
- `lib/prelude.md` is the library written in the language.
- `lean/` is the reference interpreter and the proofs that it obeys the specification.

```
./check
cd lean && lake build --wfail && lake test && lake lint
```
