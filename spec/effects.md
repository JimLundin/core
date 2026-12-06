# Effects, defined in the core

K1 and E3 are definitions: they say which core type a row stands for. E1, E2 and H1 to H3 define performing, sequencing and `<E|` as core functions over that sum. E4, M1 and M2 are theorems about them.

An effect is a sum of operations, each with its columns, together with what each one is answered with. It is written as a function from its operations to the types of their replies:

```
Ask: Effect = { Ask: (n: Nat) |> Nat }
```

A request is an operation beside `k`, the rest of the run, which waits for the reply and gives `X`, what the run finally gives: `(Ask[n], k: ((r: Nat) |> X))`. A row of several effects is the block of them: `|E, F>` asks with the operations of `{ E, F }`, whose first cases are E's.

```
K1  Effect                    ≡  a function from a sum of operations to Type: the reply to each

E1  Op[u]                     ≡  (Op[u], k = (r |> r))
E2  x = (Op[u], k) |> rest    ≡  (Op[u], w |> (x = k[w] |> rest))
E3  (a) |E> b                 ≡  (a) |> X,  where X = { b, (o, k: ((r: E[o]) |> X)) }
E4  |>                        ≡  |E> with no cases in E
E5  x = c |> x                ≡  c
E6  y = (x = c |> f) |> g     ≡  x = c |> (y = f |> g)

M1  <|                        ≡  <E| with no cases in E
M2  (x: T |E> body) <| v      ≡  x: T = v |E> body

H1  h <E| v                   ≡  h <| v                         v finished
H2  h <E| (Op[u], k)          ≡  h <| (Op[u], w |> h <E| k[w])   Op in E
H3  h <E| (Op[u], k)          ≡  (Op[u], w |> h <E| k[w])        Op not in E
```

On the left of E1, `Op[u]` is a step that performs; on the right it is the operation, a value of E's sum.

E5 and E6 say that a chain of steps has one meaning: ending with "and give that back" changes nothing, and steps may be grouped either way. Without them `a |> b |> c` could be read two ways.

There are two slots and each arrow fills its own. `|>` leaves a value open and `<|` fills it; `|E>` leaves the answers to E open and `<E|` fills them. M2 is the central equation with a row: filling the value leaves the row open. H3 passes on a request the handler does not answer, with the handler still inside `k`. So a row cancels: for `c: () |E, F> B`, `h <E| c` is `() |F> C`. M1 follows from H1, since a run with no requests is finished.

K1 keeps the shape of a request fixed, an operation and then `k`, so that the sum in E3 is well-founded: it is the form of an inductive type.

The sum in E3 is read with R2: between two requests a run is finite, and the chain of requests may be endless. A run is a tree of requests whose depth is not bounded, with a finite piece of core program at every node.

E1: performing is the request with nothing left to do. E2: a step after a request moves into its `k`. Together they give `x = Op[u] |> rest ≡ (Op[u], x |> rest)`. E3 is what a row means: T(B) = B + F(T(B)), finished or a request. E4 is E3 with an empty sum, since `{x} ≡ x`. `(n: Nat) |Ask> Nat`, the type of `Ask` used as a function, follows from E1 and E3.

A computation is a sum: finished, or a request carrying the rest. So a handler is a function out of a sum, and it is written as one: arms in braces. `<|` picks an arm once; `<E|` picks an arm at every step.

A step that asks is a `=` whose value the handler supplies. The type of such a computation is T(B) = B + F(T(B)): finished, or a request carrying the rest.

In the core, with the sum of E3 built by `First` and `Second`, these are functions:

```core-defs
Finish = v |> First <| v
Perform = o |> Second <| (o, Finish)
Sequence = (c, rest) |> {
  v |> rest <| v
  (o, k) |> Second <| (o, w |> Sequence <| (k <| w, rest))
} <| c
Handle = (h, c) |> {
  v |> h <| (First <| v)
  (o, k) |> h <| (Second <| (o, w |> Handle <| (h, k <| w)))
} <| c
HandleFirst = (h, c) |> {
  v |> h <| (First <| v)
  (o, k) |> {
    e |> h <| (Second <| (e, w |> HandleFirst <| (h, k <| w)))
    f |> Second <| (f, w |> HandleFirst <| (h, k <| w))
  } <| o
} <| c
```

`Finish` gives a finished run and `Perform` is E1. `Sequence` is E2: a finished run goes on with `rest`, and a request takes `rest` into its `k`. `Handle` is H1 and H2 for a handler that answers every operation. `HandleFirst` is H1 to H3 for a row `E, F`: it answers the operations of `First`, which are E's, and passes those of `Second` on without their tag, so the row that is left is F. A handler is given the run itself, so it is a block: an arm for the finished value, then one for a request. Where a row is left, what a handler gives is a run of that row, as `k` is.

```core-defs
AddTen     = { v |> v, (o, k) |> k <| (IntAdd <| (o, 10)) }
Quiet      = { v |> v, (o, k) |> k <| () }
AddTenIn   = { v |> Finish <| v, (o, k) |> k <| (IntAdd <| (o, 10)) }
AskTwice = Sequence <| (
  Perform <| 1
  a |> Sequence <| (Perform <| 2, b |> Finish <| (IntAdd <| (a, b)))
)
AskThenSay = Sequence <| (
  Perform <| (First <| 1)
  a |> Sequence <| (Perform <| (Second <| a), z |> Finish <| a)
)
```

A run gives its first request; what comes after waits in `k`, and is run as far as it can be without the reply. A definition that needs R2 is the exception: inside `k` it is left as it is. `AddTen` answers each request with ten more than it asked about. `AskThenSay` asks in a row of two effects; `HandleFirst` answers the first and leaves the second, and `AddTenIn` is `AddTen` for when a row is left.

```core-runs
Perform <| 1                                                   ⇒  Second <| (1, v |> First <| v)
AskTwice                                                       ⇒
  Second <| (1, a |> Second <| (2, b |> Finish <| (IntAdd <| (a, b))))
Sequence <| (Finish <| 3, x |> Finish <| x)                    ⇒  Finish <| 3
Sequence <| (Perform <| 1, x |> Finish <| x)                   ⇒  Perform <| 1
Handle <| (AddTen, Finish <| 3)                                ⇒  3
Handle <| (AddTen, AskTwice)                                   ⇒  23
HandleFirst <| (AddTenIn, AskThenSay)                          ⇒  Second <| (11, z |> First <| 11)
Handle <| (Quiet, HandleFirst <| (AddTenIn, AskThenSay))       ⇒  11
```

`Chat` is R2 written in the core, with a row of two effects: `First <| ()` reads a line and `Second <| line` prints it. Print's reply is not used. The run stops at the first read, and inside it at the print; the `Chat` after the print is left as it is. `ReadOnce` answers a read with 5 and stops at the first print, giving what was printed. `Later` answers a request with a function that waits for the reply. That function is the rest of the run as much as `k` is, so after the read and the print the next `Chat` is left as it is inside it. `Ticks` names itself in `k` without an argument, and is left there in the same way. A `Chat` written inside a function is left as it is as well, though `ReadOnce` would end it, and runs when the function is applied. Without a request between, the same loop is refused, and so is a definition with no request and no smaller argument, even when its use sits beside a request.

```core-defs
Chat = u |> Sequence <| (
  Perform <| (First <| ())
  line |> Sequence <| (Perform <| (Second <| line), z |> Chat <| ())
)
ReadOnce = { v |> v, (o, k) |> { r |> k <| 5, p |> p } <| o }
Later = { v |> v, (o, k) |> (reply |> k <| reply) }
Ticks = n |> Second <| (n, w |> Ticks)
```

```core-runs
Chat <| ()                        ⇒
  Second <| (First <| (), w |> Second <| (Second <| w, z |> Chat <| ()))
Handle <| (ReadOnce, Chat <| ())  ⇒  5
Handle <| (Later, Chat <| ())     ⇒  line |> z |> Handle <| (Later, Chat <| ())
Handle <| (Later, Chat <| ()) <| "hi" <| ()  ⇒  line |> z |> Handle <| (Later, Chat <| ())
Ticks <| 1                        ⇒  Second <| (1, w |> Ticks)
x |> Handle <| (ReadOnce, Chat <| ())          ⇒  x |> Handle <| (ReadOnce, Chat <| ())
(x |> Handle <| (ReadOnce, Chat <| ())) <| ()  ⇒  5
Silent = (u |> Sequence <| (Finish <| (), z |> Silent <| ())) |> Silent <| ()  ⇒  refused
Loop = (n |> Second <| (n, w |> Loop <| (w, 1))) |>
  Handle <| ({ v |> v, (o, k) |> o }, Loop <| 5)  ⇒  5
Beside = (n |> (Second <| (n, Finish), Beside <| n)) |> Beside <| 5  ⇒  refused
```

`Positive` asks until the answer is above 0, and `Rounds` adds such answers up until the total is above 10. The request that stands between the uses of `Rounds` is the one `Positive` gives. It is given in an arm of a case that is not decided before `total` is known, and it is reached by running `Rounds` as it runs once its functions are applied. Inside a function `Rounds` is left as it is, as `Chat` is.

```core-defs
Positive = u |> Sequence <| (
  Perform <| ()
  n |> { (m, z) |> Finish <| m, w |> Positive <| () } <| (Greater <| (n, 0))
)
Rounds = total |> {
  (m, z) |> Finish <| m
  w |> Sequence <| (Positive <| (), n |> Rounds <| (IntAdd <| (total, n)))
} <| (Greater <| (total, 10))
```

```core-runs
Handle <| ({ v |> v, (o, k) |> k <| 4 }, Rounds <| 0)   ⇒  12
Handle <| ({ v |> v, (o, k) |> k <| 4 }, Rounds <| 11)  ⇒  11
total |> Rounds <| total                                ⇒  total |> Rounds <| total
```

## Failing

`Fail` is an effect whose request is never answered, `Fail: Effect = { Fail: () |> {} }`: its one operation has no columns, and its reply is of the empty sum. A test is a function that performs it, and "otherwise" is its handler:

```
F1  { A } |> { B } <| v     ≡  { (Fail: (), k) |> { B } <| v, r |> r } <Fail| ({ A } <| v)
```

In the core, the handler that gives `b` in place of a failure is `Otherwise <| b`:

```core-defs
Otherwise = b |> { v |> v, (o, k) |> b }
```

```core-runs
Handle <| (Otherwise <| 0, Finish <| 5)                                    ⇒  5
Handle <| (Otherwise <| 0, Sequence <| (Perform <| (), x |> Finish <| 5))   ⇒  0
```

The handler covers the whole of A: a failure anywhere in an arm, in a test, a step or its result, tries what comes next. No place in an arm is privileged. `Fail` therefore always means "not this one"; an error that must not be caught by a later arm is another effect, declared for it. What an arm performed before failing has already happened and is not undone.

**Tests.** `Test` is a comparison as a test: it finishes with the pair when the comparison holds, and performs `Fail` when it does not, so that "otherwise" can answer it. `Not` is a handler: it answers the `Fail` of its test, and fails in turn when the test holds.

```core-defs
Test = { v |> Finish <| v, w |> Perform <| () }
Not  = { v |> Perform <| (), (o, k) |> Finish <| () }
```

```core-runs
Handle <| (Otherwise <| 0, Sequence <| (Test <| (Less <| (1, 2)), x |> Finish <| 5))   ⇒  5
Handle <| (Otherwise <| 0, Sequence <| (Test <| (Less <| (2, 1)), x |> Finish <| 5))   ⇒  0
Handle <| (Otherwise <| 0, Handle <| (Not, Finish <| 3))              ⇒  0
Handle <| (Otherwise <| 0, Handle <| (Not, Perform <| ()))            ⇒  ()
```
