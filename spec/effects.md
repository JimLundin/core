# Effects, defined in the core

K1 and E3 are definitions: they say which core type a row stands for. E1, E2 and H1 to H3 define performing, sequencing and `<E|` as core maps over those cases. E4, M1 and M2 are theorems about them.

An effect is a sum of operations, each with its columns, together with what each one is answered with. It is written as a function from its operations to the types of their replies:

```
Get: Effect = { Get: (n: Nat) |> Nat }
```

A request is an operation beside `k`, the rest of the run, which waits for the reply and gives `X`, what the run finally gives: `Ask <| (operation <| Get[n], rest <| k: ((reply: Nat) |> X))`. The rest is an opened name, `reply`, and `k[w]` is `k` given the reply `w`, `k <| (reply <| w)`. A row of several effects is written `|E, F>`: it asks with the operations of E and with those of F.

```
K1  Effect                    ≡  a function from a sum of operations to Type: the reply to each

E1  Op[u]                     ≡  Ask <| (operation <| Op[u], rest <| (reply |> Done <| reply))
E2  x = (Ask <| (operation <| o, rest <| k)) |> next
                              ≡  Ask <| (operation <| o, rest <| (reply |> (x = k[reply] |> next)))
E3  (a) |E> b                 ≡  (a) |> X,
                                 where X = { Done |> b, Ask |> (operation <| o, rest <| k: ((reply: E[o]) |> X)) }
E4  |>                        ≡  |E> with no cases in E
E5  x = c |> x                ≡  c
E6  y = (x = c |> f) |> g     ≡  x = c |> (y = f |> g)

M1  <|                        ≡  <E| with no cases in E
M2  (x: T |E> body) <| (x <| v)  ≡  x: T = v |E> body

H1  h <E| (Done <| v)         ≡  h <| (Done <| v)
H2  h <E| (Ask <| (operation <| Op[u], rest <| k))
                              ≡  h <| (Ask <| (operation <| Op[u], rest <| (reply |> h <E| k[reply])))   Op in E
H3  h <E| (Ask <| (operation <| Op[u], rest <| k))
                              ≡  Ask <| (operation <| Op[u], rest <| (reply |> h <E| k[reply]))          Op not in E
```

On the left of E1, `Op[u]` is a step that performs; on the right it is the operation, a case of E.

E5 and E6 say that a chain of steps has one meaning: ending with "and give that back" changes nothing, and steps may be grouped either way. Without them `a |> b |> c` could be read two ways.

There are two slots and each arrow fills its own. `|>` leaves a value open and `<|` fills it; `|E>` leaves the answers to E open and `<E|` fills them. M2 is the central equation with a row: filling the value leaves the row open. H3 passes on a request the handler does not answer, with the handler still inside `k`. So a row cancels: for `c: () |E, F> B`, `h <E| c` is `() |F> C`. M1 follows from H1, since a run with no requests is finished.

K1 keeps the shape of a request fixed, an operation and then `k`, so that the type in E3 is well-founded: it is the form of an inductive type.

The chain of requests in E3 may be endless: a run is a tree of requests whose depth is not bounded.

E1: performing is the request with nothing left to do. E2: a step after a request moves into its `k`. Together they give `x = Op[u] |> next ≡ Ask <| (operation <| Op[u], rest <| (x |> next))`, with the rest opened on `reply` in place of `x`. E3 is what a row means: T(B) = B + F(T(B)), finished or a request. E4 is E3 with no request. `(n: Nat) |Get> Nat`, the type of `Get` used as a function, follows from E1 and E3.

A computation is a case: finished, or a request carrying the rest. So a handler is a map that chooses on a case, and it is written as one: an opened `Done` beside an opened `Ask`. `<|` chooses once; `<E|` chooses at every step.

## In the core

In the core, a run is a filled name. `Done <| v` is a finished run that gives `v`, and `Ask <| (operation <| o, rest <| k)` is a request: the operation `o`, and `k`, the rest of the run, which is given the reply as `reply <| w`. Every map takes what it is given under a name: `Perform` takes `asked`, `Sequence` takes `run` and then `next`, and `Handle` takes `run` and then `handler`.

Inside `x |> f` the name `x` stands for what it is filled with, so a map cannot fill `x` itself there. `Request` and `Answer` fill `Ask` and `reply` from outside, and a map that calls itself with the names it was given calls `again`, a definition made before those names are opened.

```core-defs
Finish  = reply |> Done <| reply
Perform = asked |> Ask <| (operation <| asked, rest <| Finish)
Request = asked |> then |> Ask <| (operation <| asked, rest <| then)
Answer  = value |> reply <| value
Sequence = again = (later |> after |> Sequence <| (run <| later) <| (next <| after)) |>
  run |> next |> {
    Done |> next <| (reply <| Done)
    Ask |> Request <| (asked <| ((operation |> operation) <| Ask)) <| (then <| (
      reply |> again <|
        (later <| ((rest |> rest) <| Ask <| (Answer <| (value <| reply)))) <|
        (after <| next)
    ))
  } <| run
Handle = again = (later |> after |> Handle <| (run <| later) <| (handler <| after)) |>
  run |> handler |> {
    Done |> handler <| (Finish <| (reply <| Done))
    Ask |> handler <| (Request <| (asked <| ((operation |> operation) <| Ask)) <| (then <| (
      reply |> again <|
        (later <| ((rest |> rest) <| Ask <| (Answer <| (value <| reply)))) <|
        (after <| handler)
    )))
  } <| run
HandleFirst = again = (later |> after |> HandleFirst <| (run <| later) <| (handler <| after)) |>
  run |> handler |> {
    Done |> handler <| (Finish <| (reply <| Done))
    Ask |> resume = (
      reply |> again <|
        (later <| ((rest |> rest) <| Ask <| (Answer <| (value <| reply)))) <|
        (after <| handler)
    ) |> {
      Here |> handler <| (Request <| (asked <| Here) <| (then <| resume))
      There |> Request <| (asked <| There) <| (then <| resume)
    } <| ((operation |> operation) <| Ask)
  } <| run
```

`Finish` gives a finished run, and `Perform` is E1. `Sequence` is E2: a finished run goes on with `next`, and a request takes `next` into its `rest`. `Handle` is H1 and H2 for a handler that answers every operation. `HandleFirst` is H1 to H3 for a row `E, F` whose operations are written `Here <| e` for those of E and `There <| f` for those of F: it answers those of E and passes those of F on without their name, so the row that is left is F. A handler is given the run itself, so it is a comma of an opened `Done` and an opened `Ask`. Where a row is left, what a handler gives is a run of that row, as `rest` is.

```core-defs
Echo = {
  Done |> Done
  Ask |> (rest |> rest) <| Ask <| (reply <| (Heard <| ((operation |> operation) <| Ask)))
}
Quiet = { Done |> Done, Ask |> (rest |> rest) <| Ask <| (reply <| ()) }
EchoIn = {
  Done |> Finish <| (reply <| Done)
  Ask |> (rest |> rest) <| Ask <| (reply <| (Heard <| ((operation |> operation) <| Ask)))
}
AskTwice = Sequence <| (run <| (Perform <| (asked <| Ping))) <| (next <| (
  reply |> first = reply |> Sequence <| (run <| (Perform <| (asked <| Pong))) <| (next <| (
    reply |> Done <| (Pair <| (one <| first, two <| reply))
  ))
))
AskThenSay = Sequence <| (run <| (Perform <| (asked <| (Here <| Ping)))) <| (next <| (
  reply |> heard = reply |> Sequence <| (run <| (Perform <| (asked <| (There <| heard)))) <| (
    next <| (reply |> Done <| heard)
  )
))
```

A run gives its first request; what comes after waits in `rest`, and is run as far as it can be without the reply. `Echo` answers each request with what it asked about, held by `Heard`. `AskThenSay` asks in a row of two effects; `HandleFirst` answers the first and leaves the second, and `EchoIn` is `Echo` for when a row is left.

```core-runs
Perform <| (asked <| Ping)  ⇒  Ask <| (operation <| Ping, rest <| Finish)
AskTwice  ⇒
  Ask <| (operation <| Ping, rest <| (reply |> first = reply |> Ask <| (
    operation <| Pong
    rest <| (reply |> Done <| (Pair <| (one <| first, two <| reply)))
  )))
Sequence <| (run <| (Done <| Found)) <| (next <| Finish)  ⇒  Done <| Found
Sequence <| (run <| (Perform <| (asked <| Ping))) <| (next <| Finish)  ⇒  Perform <| (asked <| Ping)
Handle <| (run <| (Done <| Found)) <| (handler <| Echo)  ⇒  Found
Handle <| (run <| AskTwice) <| (handler <| Echo)  ⇒
  Pair <| (one <| (Heard <| Ping), two <| (Heard <| Pong))
HandleFirst <| (run <| AskThenSay) <| (handler <| EchoIn)  ⇒
  Ask <| (operation <| (Heard <| Ping), rest <| (reply |> Done <| (Heard <| Ping)))
Handle <| (run <| (HandleFirst <| (run <| AskThenSay) <| (handler <| EchoIn))) <|
  (handler <| Quiet)  ⇒  Heard <| Ping
```

A run may be endless. `Ticks` asks once and leaves itself in `rest`, where it is left as it is written until a reply is given.

```core-defs
Ticks = count |> Ask <| (operation <| count, rest <| (reply |> Ticks))
```

```core-runs
Ticks <| (count <| Once)  ⇒  Ask <| (operation <| Once, rest <| (reply |> Ticks))
```

## Failing

`Fail` is an effect whose request is never answered, `Fail: Effect = { Fail: () |> () }`: its one operation has no columns, and no reply is ever given to it. A test is a map that performs it, and "otherwise" is its handler:

```
F1  { A } |> { B } <| v     ≡  { Done |> Done, Ask |> { B } <| v } <Fail| ({ A } <| v)
```

In the core, the handler that gives `b` in place of a failure is `Otherwise <| (value <| b)`:

```core-defs
Otherwise = value |> { Done |> Done, Ask |> value }
OrNone    = Otherwise <| (value <| None)
```

```core-runs
Handle <| (run <| (Done <| Found)) <| (handler <| OrNone)  ⇒  Found
Handle <| (run <| (Perform <| (asked <| Fail))) <| (handler <| OrNone)  ⇒  None
```

The handler covers the whole of A: a failure anywhere in an arm, in a test, a step or its result, tries what comes next. No place in an arm is privileged. `Fail` therefore always means "not this one"; an error that must not be caught by a later arm is another effect, declared for it. What an arm performed before failing has already happened and is not undone.

**Tests.** `Test` is a choice as a test: given `Yes` holding a value it finishes with the value, and given `No` it performs `Fail`, so that "otherwise" can answer it. `Not` is a handler: it answers the `Fail` of its test, and fails in turn when the test holds.

```core-defs
Test = { Yes |> Done <| Yes, No |> Perform <| (asked <| Fail) }
Not  = { Done |> Perform <| (asked <| Fail), Ask |> Done <| () }
```

```core-runs
Handle <| (run <| (Sequence <| (run <| (Test <| (Yes <| Found))) <| (next <| Finish))) <|
  (handler <| OrNone)  ⇒  Found
Handle <| (run <| (Sequence <| (run <| (Test <| (No <| Found))) <| (next <| Finish))) <|
  (handler <| OrNone)  ⇒  None
Handle <| (run <| (Handle <| (run <| (Done <| Found)) <| (handler <| Not))) <|
  (handler <| OrNone)  ⇒  None
Handle <| (run <| (Handle <| (run <| (Perform <| (asked <| Fail))) <| (handler <| Not))) <|
  (handler <| OrNone)  ⇒  ()
```
