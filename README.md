# Core

A programming language defined by equations.

- `spec/core.md` is the specification.
- `lib/prelude.md` is the library written in the language.
- `lean/` is the reference interpreter and the proofs that it obeys the specification.

```
./budget
cd lean && lake build --wfail && lake test && lake lint
```
