# Where the OCaml implementation falls short

The OCaml implementation lives outside this repository. These are the places where it disagrees with the equations in `../spec/core.md`.

The equations decide these, and each is a defect until it is fixed. Found on 4 December 2026 by running both sides of the equations:

- **Filling with a product is not applying.** `f <| (u, v) ≡ f[u, v]` does not hold: `Plus <| (1, 2)` and `Plus[(1, 2)]` are refused with "expected Int, got (Int, Int)", while `Plus[1, 2]` gives 3. The implementation counts arguments; the equations say a function takes one product. For the same reason a `k` that waits for `()` is called `k[]`.
- **A handler cannot be filled once.** H1 holds for a block written in place, but a named handler is refused after `<|`, and named handlers are inlined where they are used.
- **"Otherwise" on a handler.** `{ A } |> { B }` is not accepted before `<E|`.
- **An effect is not yet a type.** The declaration is read for its operations only. `Ask[Nat]`, the sum E3 speaks of, cannot be written as a type, and `X` is not checked beyond its place in `k`.
- **A request's `k` written in place.** In `Ask[One, w |> x = f[w] |> g[x]]` the `=` is read as naming a column. Naming the function first works.

- **I3 and I4 are not implemented.** A generic's `: Type` or `: Effect` must be written, and so must `: Effect` on a declaration.
- **Stages are merged.** A header in stages is treated as one product, so `PlusTo <| 1` alone is refused, and `(A: Type, x: A) |> x` without a signature is refused too.
- **M2 with the row written.** `Next <Ask| { x = One |Ask> Ask[x] }` is refused: the arm's row is counted on the definition although the handler answers it. With `|>` in its place both sides give 2.

- **F1 is not what runs.** A failure in an arm's result goes outward today and only a failure before the last arrow tries the next arm: with `Small = (n: Int) |Fail> (n < 10) |> n`, `{ n |Fail> (n > 0) |> Small[n] } |> { n |> 0 }` on 50 fails, where F1 gives 0.

- **R1 and R2 are not checked.** Any definition may refer to itself. `Indent` in `json.core` counts an `Int` down and never ends on a negative number.

Run on 4 December 2026, both sides agreeing: E1 (also with `k` by name), E2 under a handler that resumes once and one that resumes twice, E3 on a finished run and on a request, and H1 and H2 against a handler written by hand as a recursive function over the sum.

Fixed in the last round: `Bool` is gone from the prelude, `nat.core`, the examples and the toolchain's tests (`Try` gives a test's result as a `Maybe`, and data that had two states has a named sum); the formatter refuses a case written with brackets; a performed step is a step as an item of a product too; and a named product is taken apart as it is declared, `Todo: (text, state) = old`.

One item was not a defect: a signature's column names are not visible in its arms, because a signature describes and a header binds.
