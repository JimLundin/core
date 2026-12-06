# Core

A programming language defined by equations.

- `spec/core.md` is the specification.
- `lean/` is the reference interpreter and the proofs that it obeys the specification.

```
./budget
cd lean && lake build --wfail && lake test && lake lint
```
