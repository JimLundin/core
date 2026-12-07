# Effects, defined in the core

K1 and E3 are definitions: they say which core type a row stands for. E1, E2 and H1 to H3 define performing, sequencing and `<E|` as core maps over those cases. E4, M1 and M2 are theorems about them.

An effect is a sum of operations, each with its columns, together with what each one is answered with. It is written as a function from its operations to the types of their replies:

```
Get: Effect = { Get: (n: Nat) |> Nat }
```

A request is an operation beside `k`, the rest of the run, which waits for the reply and gives `X`, what the run finally gives: `Ask <| (operation <| Get[n], rest <| k: ((reply: Nat) |> X))`. The rest is an opened name, `reply`, and `k[w]` is `k` met with the reply `w`, `k <|> (reply <| w)`. A row of several effects is written `|E, F>`: it asks with the operations of E and with those of F. `Sequence`, `Handle` and `HandleFirst` are the named things of the same names below.

```
K1  Effect                    ≡  a function from a sum of operations to Type: the reply to each

E1  Op[u]                     ≡  Ask <| (operation <| Op[u], rest <| (reply |> Done <| reply))
E2  Sequence <|> (run <| Ask <| (operation <| o, rest <| k)) <|> (next <| n)
                              ≡  Ask <| (operation <| o, rest <| (reply |> Sequence <|> (run <| k[reply]) <|> (next <| n)))
E3  (a) |E> b                 ≡  (a) |> X,
                                 X the least type with { Done |> b, Ask |> (operation <| o, rest <| k: ((reply: E[o]) |> X)) }
E4  |>                        ≡  |E> with no cases in E
E5  Sequence <|> (run <| c) <|> (next <| (reply |> Done <| reply))  ≡  c
E6  Sequence <|> (run <| Sequence <|> (run <| c) <|> (next <| f)) <|> (next <| g)
                              ≡  Sequence <|> (run <| c) <|> (next <| (reply |> Sequence <|> (run <| f[reply]) <|> (next <| g)))

M1  <|>                       ≡  <E| with no cases in E
M2  (x: T |E> body) <|> (x <| v)  ≡  |E> body, where x holds v

H1  h <E| (Done <| v)         ≡  h <|> (Done <| v)
H2  h <E| (Ask <| (operation <| Op[u], rest <| k))
                              ≡  h <|> (Ask <| (operation <| Op[u], rest <| (reply |> h <E| k[reply])))   Op in E
H3  h <E| (Ask <| (operation <| Op[u], rest <| k))
                              ≡  Ask <| (operation <| Op[u], rest <| (reply |> h <E| k[reply]))          Op not in E
```

On the left of E1, `Op[u]` is a step that performs; on the right it is the operation, a case of E.

E5 and E6 say that a chain of steps has one meaning: ending with "and give that back" changes nothing, and steps may be grouped either way.

There are two slots and each arrow fills its own. `|>` leaves a value open and a meeting fills it; `|E>` leaves the answers to E open and `<E|` fills them. M2 is the central equation with a row: filling the value leaves the row open. H3 passes on a request the handler does not answer, with the handler still inside `k`. So a row cancels: for `c: () |E, F> B`, `h <E| c` is `() |F> C`. M1 follows from H1, since a run with no requests is finished.

K1 keeps the shape of a request fixed, an operation and then `k`, so that the type in E3 is well-founded: it is the form of an inductive type.

The chain of requests in E3 may be endless: a run is a tree of requests whose depth is not bounded.

E1: performing is the request with nothing left to do. E2: a step after a request moves into its `k`. E3 is what a row means: T(B) = B + F(T(B)), finished or a request. E4 is E3 with no request. `(n: Nat) |Get> Nat`, the type of `Get` used as a function, follows from E1 and E3.

A computation is a case: finished, or a request carrying the rest. So a handler is a map that chooses on a case, and it is written as one: an opened `Done` beside an opened `Ask`. A meeting chooses once; `<E|` chooses at every step.

## In the core

In the core, a run is a filled name. `Done <| v` is a finished run that gives `v`, and `Ask <| (operation <| o, rest <| k)` is a request: the operation `o`, and `k`, the rest of the run, which is met with the reply as `reply <| w`. Every map takes what it is given under a name: `Perform` takes `asked`, `Sequence` takes `run` and then `next`, and `Handle` takes `run` and then `handler`.

Inside `reply <| a` the word `reply` is what that filling holds, so a map that has a reply in hand cannot write `reply <| reply`. `Answer` fills `reply` from outside, and `Request` fills `Ask` from outside. A map that goes on step by step through a run holds itself in a filled name, `loop`, which chooses on the run: it is unrolled each time it meets a finished run or a request.

```core-defs
Finish <| reply |> Done <| reply
Perform <| asked |> Ask <| (operation <| asked, rest <| Finish)
Request <| asked |> then |> Ask <| (operation <| asked, rest <| then)
Answer <| value |> reply <| value
Sequence <| run |> next |> (loop |> loop) <|> (loop <| {
  Done |> next <|> (reply <| Done)
  Ask |> Request <|> (asked <| (operation |> operation) <|> Ask) <|> (then <| (
    reply |> loop <|> ((rest |> rest) <|> Ask <|> (Answer <|> (value <| reply)))
  ))
}) <|> run
Handle <| run |> handler |> (loop |> loop) <|> (loop <| {
  Done |> handler <|> (Finish <|> (reply <| Done))
  Ask |> handler <|> (Request <|> (asked <| (operation |> operation) <|> Ask) <|> (then <| (
    reply |> loop <|> ((rest |> rest) <|> Ask <|> (Answer <|> (value <| reply)))
  )))
}) <|> run
HandleFirst <| run |> handler |> (loop |> loop) <|> (loop <| {
  Done |> handler <|> (Finish <|> (reply <| Done))
  Ask |> (resume |> {
    Here |> handler <|> (Request <|> (asked <| Here) <|> (then <| resume))
    There |> Request <|> (asked <| There) <|> (then <| resume)
  } <|> ((operation |> operation) <|> Ask)) <|> (resume <| (
    reply |> loop <|> ((rest |> rest) <|> Ask <|> (Answer <|> (value <| reply)))
  ))
}) <|> run
```

`Finish` gives a finished run, and `Perform` is E1. `Sequence` is E2: a finished run goes on with `next`, and a request takes `next` into its `rest`. `Handle` is H1 and H2 for a handler that answers every operation. `HandleFirst` is H1 to H3 for a row `E, F` whose operations are written `Here <| e` for those of E and `There <| f` for those of F: it answers those of E and passes those of F on without their name, so the row that is left is F. A handler is given the run itself, so it is an opened `Done` beside an opened `Ask`. Where a row is left, what a handler gives is a run of that row, as `rest` is.

```core-defs
Ping <| Ping <| ()
Pong <| Pong <| ()
Found <| Found <| ()
Echo <| {
  Done |> Done
  Ask |> (rest |> rest) <|> Ask <|> (reply <| Heard <| (operation |> operation) <|> Ask)
}
Quiet <| { Done |> Done, Ask |> (rest |> rest) <|> Ask <|> (reply <| ()) }
EchoIn <| {
  Done |> Finish <|> (reply <| Done)
  Ask |> (rest |> rest) <|> Ask <|> (reply <| Heard <| (operation |> operation) <|> Ask)
}
AskTwice <| Sequence <|> (run <| Perform <|> (asked <| Ping)) <|> (next <| (
  reply |> (first |> Sequence <|> (run <| Perform <|> (asked <| Pong)) <|> (next <| (
    reply |> Done <| Pair <| (one <| first, two <| reply)
  ))) <|> (first <| reply)
))
AskThenSay <| Sequence <|> (run <| Perform <|> (asked <| Here <| Ping)) <|> (next <| (
  reply |> (heard |> Sequence <|> (run <| Perform <|> (asked <| There <| heard)) <|> (
    next <| reply |> Done <| heard
  )) <|> (heard <| reply)
))
```

A run gives its first request; what comes after waits in `rest`, and is run as far as it can be without the reply. `Echo` answers each request with what it asked about, held by `Heard`. `AskThenSay` asks in a row of two effects; `HandleFirst` answers the first and leaves the second, and `EchoIn` is `Echo` for when a row is left.

```core-runs
Perform <|> (asked <| Ping)  ⇒  Ask <| (operation <| Ping, rest <| Finish)
AskTwice  ⇒
  Ask <| (operation <| Ping, rest <| (reply |> (first |> Ask <| (
    operation <| Pong
    rest <| (reply |> Done <| Pair <| (one <| first, two <| reply))
  )) <|> (first <| reply)))
Sequence <|> (run <| Done <| Found) <|> (next <| Finish)  ⇒  Done <| Found
Sequence <|> (run <| Perform <|> (asked <| Ping)) <|> (next <| Finish)  ⇒
  Perform <|> (asked <| Ping)
Handle <|> (run <| Done <| Found) <|> (handler <| Echo)  ⇒  Found
Handle <|> (run <| AskTwice) <|> (handler <| Echo)  ⇒
  Pair <| (one <| Heard <| Ping, two <| Heard <| Pong)
HandleFirst <|> (run <| AskThenSay) <|> (handler <| EchoIn)  ⇒
  Ask <| (operation <| Heard <| Ping, rest <| (reply |> Done <| Heard <| Ping))
Handle <|> (run <| HandleFirst <|> (run <| AskThenSay) <|> (handler <| EchoIn)) <|>
  (handler <| Quiet)  ⇒  Heard <| Ping
```

A meeting is the same in either order, so a map may as well be met from the right by what it takes.

```core-runs
(asked <| Ping) <|> Perform  ⇒  Ask <| (operation <| Ping, rest <| Finish)
(reply <| Found) <|> Finish  ⇒  Done <| Found
(Done <| Found) <|> Echo  ⇒  Found
(Ask <| (operation <| Ping, rest <| Finish)) <|> Echo  ⇒  Done <| Heard <| Ping
(next <| Finish) <|> ((run <| Done <| Found) <|> Sequence)  ⇒  Done <| Found
(handler <| Echo) <|> ((run <| AskTwice) <|> Handle)  ⇒
  Pair <| (one <| Heard <| Ping, two <| Heard <| Pong)
```

A run may be endless. `Chat` is a run without end, with a row of two effects: `Here <| Read` reads a line and `There <| line` prints it. The reply to a print is not used. The run stops at the first read, and inside it at the print; the `Chat` after the print is left as it is written, since `Chat` holds one opened name and cannot choose at once. `ReadOnce` answers a read with `Hi` and stops at the first print, giving what was printed. `Later` answers a request with a map that waits for the reply; that map is the rest of the run as much as `rest` is, so after the read and the print the next `Chat` is left as it is inside it. `Ticks` names itself in `rest` without meeting anything, and is left there in the same way. A `Chat` written inside an opened name is left as it is as well, though `ReadOnce` would end it, and runs when the name is filled.

```core-defs
Read <| Read <| ()
Hi <| Hi <| ()
Once <| Once <| ()
Chat <| u |> Sequence <|> (run <| Perform <|> (asked <| Here <| Read)) <|> (next <| (
  reply |> Sequence <|> (run <| Perform <|> (asked <| There <| reply)) <|> (next <| (
    reply |> Chat <|> (u <| ())
  ))
))
ReadOnce <| {
  Done |> Done
  Ask |> {
    Here |> (rest |> rest) <|> Ask <|> (reply <| Hi)
    There |> There
  } <|> ((operation |> operation) <|> Ask)
}
Later <| { Done |> Done, Ask |> reply |> (rest |> rest) <|> Ask <|> (Answer <|> (value <| reply)) }
Ticks <| count |> Ask <| (operation <| count, rest <| (reply |> Ticks))
Loop <| n |> Ask <| (operation <| n, rest <| (reply |> Loop <|> (n <| reply)))
```

```core-runs
Chat <|> (u <| ())  ⇒
  Ask <| (
    operation <| Here <| Read
    rest <| (reply |> Ask <| (
      operation <| There <| reply
      rest <| (reply |> Chat <|> (u <| ()))
    ))
  )
Handle <|> (run <| Chat <|> (u <| ())) <|> (handler <| ReadOnce)  ⇒  Hi
Handle <|> (run <| Chat <|> (u <| ())) <|> (handler <| Later) <|> (reply <| Hi) <|> (reply <| ())  ⇒
  Handle <|> (run <| Chat <|> (u <| ())) <|> (handler <| Later)
Ticks <|> (count <| Once)  ⇒  Ask <| (operation <| Once, rest <| (reply |> Ticks))
x |> Handle <|> (run <| Chat <|> (u <| ())) <|> (handler <| ReadOnce)  ⇒
  x |> Handle <|> (run <| Chat <|> (u <| ())) <|> (handler <| ReadOnce)
(x |> Handle <|> (run <| Chat <|> (u <| ())) <|> (handler <| ReadOnce)) <|> (x <| ())  ⇒  Hi
Handle <|> (run <| Loop <|> (n <| Found)) <|>
  (handler <| { Done |> Done, Ask |> (operation |> operation) <|> Ask })  ⇒  Found
```

## Failing
`Fail` is an effect whose request is never answered, `Fail: Effect = { Fail: () |> () }`: its one operation has no columns, and no reply is ever given to it. A test is a map that performs it, and "otherwise" is its handler:

```
F1  ({ A } |> { B }) <|> v  ≡  { Done |> Done, Ask |> { B } <|> v } <Fail| ({ A } <|> v)
```

In the core, the handler that gives `b` in place of a failure is `Otherwise <|> (value <| b)`:

```core-defs
Fail <| Fail <| ()
None <| None <| ()
Otherwise <| value |> { Done |> Done, Ask |> value }
OrNone <| Otherwise <|> (value <| None)
```

```core-runs
Handle <|> (run <| Done <| Found) <|> (handler <| OrNone)  ⇒  Found
Handle <|> (run <| Perform <|> (asked <| Fail)) <|> (handler <| OrNone)  ⇒  None
```

The handler covers the whole of A: a failure anywhere in an arm, in a test, a step or its result, tries what comes next. No place in an arm is privileged. `Fail` therefore always means "not this one"; an error that must not be caught by a later arm is another effect, declared for it. What an arm performed before failing has already happened and is not undone.

**Tests.** `Test` is a choice as a test: given `Yes` holding a value it finishes with the value, and given `No` it performs `Fail`, so that "otherwise" can answer it. `Not` is a handler: it answers the `Fail` of its test, and fails in turn when the test holds.

```core-defs
Test <| { Yes |> Done <| Yes, No |> Perform <|> (asked <| Fail) }
Not <| { Done |> Perform <|> (asked <| Fail), Ask |> Done <| () }
```

```core-runs
Handle <|> (run <| Sequence <|> (run <| Test <|> (Yes <| Found)) <|> (next <| Finish)) <|>
  (handler <| OrNone)  ⇒  Found
Handle <|> (run <| Sequence <|> (run <| Test <|> (No <| Found)) <|> (next <| Finish)) <|>
  (handler <| OrNone)  ⇒  None
Handle <|> (run <| Handle <|> (run <| Done <| Found) <|> (handler <| Not)) <|>
  (handler <| OrNone)  ⇒  None
Handle <|> (run <| Handle <|> (run <| Perform <|> (asked <| Fail)) <|> (handler <| Not)) <|>
  (handler <| OrNone)  ⇒  ()
```
