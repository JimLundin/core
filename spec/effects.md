# Effects, defined in the core

K1 and E3 are definitions: they say which core type a row stands for. E1, E2 and H1 to H3 define performing, sequencing and `<E|` as core maps over those cases. E4, M1 and M2 are theorems about them.

An effect is a sum of operations, each with its columns, together with what each one is answered with. It is written as a function from its operations to the types of their replies:

```
Get: Effect = { Get: (n: Nat) |> Nat }
```

A request is an operation beside `k`, the rest of the run, which waits for the reply and gives `X`, what the run finally gives: `Ask <| { operation = Get[n], rest = k: ((r: Nat) |> X) }`. A row of several effects is written `|E, F>`: it asks with the operations of E and with those of F.

```
K1  Effect                    ≡  a function from a sum of operations to Type: the reply to each

E1  Op[u]                     ≡  Ask <| { operation = Op[u], rest = (r |> Done <| r) }
E2  x = (Ask <| { operation = o, rest = k }) |> rest
                              ≡  Ask <| { operation = o, rest = w |> (x = k[w] |> rest) }
E3  (a) |E> b                 ≡  (a) |> X,
                                 where X = { Done = b, Ask = { operation = o, rest = k: ((r: E[o]) |> X) } }
E4  |>                        ≡  |E> with no cases in E
E5  x = c |> x                ≡  c
E6  y = (x = c |> f) |> g     ≡  x = c |> (y = f |> g)

M1  <|                        ≡  <E| with no cases in E
M2  (x: T |E> body) <| v      ≡  x: T = v |E> body

H1  h <E| (Done <| v)         ≡  h <| (Done <| v)
H2  h <E| (Ask <| { operation = Op[u], rest = k })
                              ≡  h <| (Ask <| { operation = Op[u], rest = w |> h <E| k[w] })   Op in E
H3  h <E| (Ask <| { operation = Op[u], rest = k })
                              ≡  Ask <| { operation = Op[u], rest = w |> h <E| k[w] }          Op not in E
```

On the left of E1, `Op[u]` is a step that performs; on the right it is the operation, a case of E.

E5 and E6 say that a chain of steps has one meaning: ending with "and give that back" changes nothing, and steps may be grouped either way. Without them `a |> b |> c` could be read two ways.

There are two slots and each arrow fills its own. `|>` leaves a value open and `<|` fills it; `|E>` leaves the answers to E open and `<E|` fills them. M2 is the central equation with a row: filling the value leaves the row open. H3 passes on a request the handler does not answer, with the handler still inside `k`. So a row cancels: for `c: () |E, F> B`, `h <E| c` is `() |F> C`. M1 follows from H1, since a run with no requests is finished.

K1 keeps the shape of a request fixed, an operation and then `k`, so that the type in E3 is well-founded: it is the form of an inductive type.

The chain of requests in E3 may be endless: a run is a tree of requests whose depth is not bounded.

E1: performing is the request with nothing left to do. E2: a step after a request moves into its `k`. Together they give `x = Op[u] |> rest ≡ Ask <| { operation = Op[u], rest = x |> rest }`. E3 is what a row means: T(B) = B + F(T(B)), finished or a request. E4 is E3 with no request. `(n: Nat) |Get> Nat`, the type of `Get` used as a function, follows from E1 and E3.

A computation is a case: finished, or a request carrying the rest. So a handler is a map that chooses on a case, and it is written as one: an entry for `Done` and one for `Ask`. `<|` chooses once; `<E|` chooses at every step.

A step that asks is a `=` whose value the handler supplies. The type of such a computation is T(B) = B + F(T(B)): finished, or a request carrying the rest.

In the core, a run is a case. `Done <| v` is a finished run that gives `v`, and `Ask <| { operation = o, rest = k }` is a request: the operation `o`, and `k`, the rest of the run, which is given the reply. These are maps:

```core-defs
Finish = v |> Done <| v
Perform = o |> Ask <| { operation = o, rest = Finish }
Sequence = run |> {
  Done = v |> next |> next <| v
  Ask = q |> next |> Ask <| {
    operation = q <| operation
    rest = w |> Sequence <| (q <| rest <| w) <| next
  }
} <| run
Handle = run |> {
  Done = v |> handler |> handler <| (Done <| v)
  Ask = q |> handler |> handler <| (Ask <| {
    operation = q <| operation
    rest = w |> Handle <| (q <| rest <| w) <| handler
  })
} <| run
HandleFirst = run |> {
  Done = v |> handler |> handler <| (Done <| v)
  Ask = q |> handler |> {
    Here = e |> handler <| (Ask <| {
      operation = e
      rest = w |> HandleFirst <| (q <| rest <| w) <| handler
    })
    There = f |> Ask <| { operation = f, rest = w |> HandleFirst <| (q <| rest <| w) <| handler }
  } <| (q <| operation)
} <| run
```

`Finish` gives a finished run, and `Perform` is E1. `Sequence` is E2: a finished run goes on with `next`, and a request takes `next` into its `rest`. `Handle` is H1 and H2 for a handler that answers every operation. `HandleFirst` is H1 to H3 for a row `E, F` whose operations are written `Here <| e` for those of E and `There <| f` for those of F: it answers those of E and passes those of F on without their index, so the row that is left is F. A handler is given the run itself, so it is a map with an entry for `Done` and one for `Ask`. Where a row is left, what a handler gives is a run of that row, as `rest` is.

```core-defs
Echo   = { Done = v |> v, Ask = q |> q <| rest <| (Heard <| (q <| operation)) }
Quiet  = { Done = v |> v, Ask = q |> q <| rest <| {} }
EchoIn = { Done = v |> Done <| v, Ask = q |> q <| rest <| (Heard <| (q <| operation)) }
AskTwice = Sequence <| (Perform <| Ping) <| (
  a |> Sequence <| (Perform <| Pong) <| (b |> Done <| (Pair <| a <| b))
)
AskThenSay = Sequence <| (Perform <| (Here <| Ping)) <| (
  a |> Sequence <| (Perform <| (There <| a)) <| (z |> Done <| a)
)
```

A run gives its first request; what comes after waits in `rest`, and is run as far as it can be without the reply. A definition that uses its own name is left as it is inside `rest` unless it can choose at once. `Echo` answers each request with what it asked about, held by `Heard`. `AskThenSay` asks in a row of two effects; `HandleFirst` answers the first and leaves the second, and `EchoIn` is `Echo` for when a row is left.

```core-runs
Perform <| Ping                                      ⇒  Ask <| { operation = Ping, rest = Finish }
AskTwice                                             ⇒
  Ask <| { operation = Ping, rest = a |> Ask <| {
    operation = Pong
    rest = b |> Done <| (Pair <| a <| b)
  } }
Sequence <| (Done <| Found) <| Finish                ⇒  Done <| Found
Sequence <| (Perform <| Ping) <| Finish              ⇒  Perform <| Ping
Handle <| (Done <| Found) <| Echo                    ⇒  Found
Handle <| AskTwice <| Echo                           ⇒  Pair <| (Heard <| Ping) <| (Heard <| Pong)
HandleFirst <| AskThenSay <| EchoIn                  ⇒
  Ask <| { operation = Heard <| Ping, rest = z |> Done <| (Heard <| Ping) }
Handle <| (HandleFirst <| AskThenSay <| EchoIn) <| Quiet   ⇒  Heard <| Ping
```

`Chat` is a run without end, with a row of two effects: `Here <| Read` reads a line and `There <| line` prints it. Print's reply is not used. The run stops at the first read, and inside it at the print; the `Chat` after the print is left as it is. `ReadOnce` answers a read with `Hi` and stops at the first print, giving what was printed. `Later` answers a request with a rule that waits for the reply. That rule is the rest of the run as much as `rest` is, so after the read and the print the next `Chat` is left as it is inside it. `Ticks` names itself in `rest` without an argument, and is left there in the same way. A `Chat` written inside a rule is left as it is as well, though `ReadOnce` would end it, and runs when the rule is applied.

```core-defs
Chat = u |> Sequence <| (Perform <| (Here <| Read)) <| (
  line |> Sequence <| (Perform <| (There <| line)) <| (z |> Chat <| u)
)
ReadOnce = {
  Done = v |> v
  Ask = q |> { Here = r |> q <| rest <| Hi, There = p |> p } <| (q <| operation)
}
Later = { Done = v |> v, Ask = q |> reply |> q <| rest <| reply }
Ticks = n |> Ask <| { operation = n, rest = w |> Ticks }
```

```core-runs
Chat <| {}                                    ⇒
  Ask <| {
    operation = Here <| Read
    rest = w |> Ask <| { operation = There <| w, rest = z |> Chat <| {} }
  }
Handle <| (Chat <| {}) <| ReadOnce            ⇒  Hi
Handle <| (Chat <| {}) <| Later               ⇒  line |> z |> Handle <| (Chat <| {}) <| Later
Handle <| (Chat <| {}) <| Later <| Hi <| {}   ⇒  line |> z |> Handle <| (Chat <| {}) <| Later
Ticks <| Once                                 ⇒  Ask <| { operation = Once, rest = w |> Ticks }
x |> Handle <| (Chat <| {}) <| ReadOnce          ⇒  x |> Handle <| (Chat <| {}) <| ReadOnce
(x |> Handle <| (Chat <| {}) <| ReadOnce) <| {}  ⇒  Hi
Loop = (n |> Ask <| { operation = n, rest = w |> Loop <| w }) |>
  Handle <| (Loop <| Found) <| { Done = v |> v, Ask = q |> q <| operation }  ⇒  Found
```

## Failing

`Fail` is an effect whose request is never answered, `Fail: Effect = { Fail: () |> {} }`: its one operation has no columns, and no reply is ever given to it. A test is a map that performs it, and "otherwise" is its handler:

```
F1  { A } |> { B } <| v     ≡  { Done = r |> r, Ask = q |> { B } <| v } <Fail| ({ A } <| v)
```

In the core, the handler that gives `b` in place of a failure is `Otherwise <| b`:

```core-defs
Otherwise = b |> { Done = v |> v, Ask = q |> b }
```

```core-runs
Handle <| (Done <| Found) <| (Otherwise <| None)                                       ⇒  Found
Handle <| (Sequence <| (Perform <| Fail) <| (x |> Done <| Found)) <| (Otherwise <| None)  ⇒  None
```

The handler covers the whole of A: a failure anywhere in an arm, in a test, a step or its result, tries what comes next. No place in an arm is privileged. `Fail` therefore always means "not this one"; an error that must not be caught by a later arm is another effect, declared for it. What an arm performed before failing has already happened and is not undone.

**Tests.** `Test` is a choice as a test: given `Yes` holding a value it finishes with the value, and given `No` it performs `Fail`, so that "otherwise" can answer it. `Not` is a handler: it answers the `Fail` of its test, and fails in turn when the test holds.

```core-defs
Test = { Yes = v |> Done <| v, No = w |> Perform <| Fail }
Not  = { Done = v |> Perform <| Fail, Ask = q |> Done <| {} }
```

```core-runs
Handle <| (Sequence <| (Test <| (Yes <| Found)) <| Finish) <| (Otherwise <| None)   ⇒  Found
Handle <| (Sequence <| (Test <| (No <| Found)) <| Finish) <| (Otherwise <| None)    ⇒  None
Handle <| (Handle <| (Done <| Found) <| Not) <| (Otherwise <| None)     ⇒  None
Handle <| (Handle <| (Perform <| Fail) <| Not) <| (Otherwise <| None)   ⇒  {}
```
