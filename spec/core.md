# Core: the language

## 1. The core, by equation

The language is defined by equations, in four layers. The other layers are restated into the first. `≡` means the two sides are the same program.

1. **Core.** Slots, the two arrows, products, sums, cases, application, recursion. No effects, no tests, nothing left out.
2. **Effects, defined in the core.** A row is a sum, and performing, sequencing and handling are functions over it. Failing is an effect, so tests live here too.
3. **Elaboration.** Fills in what was left out because the rest fixes it.
4. **Sugar** (section 2). Notation rewritten into the layers above.

A program is restated downwards: sugar away, then elaboration, then effects, and what is left is core. The equations of layers 2 to 4 are definitions over the core, or follow from it; only the core's are taken as given.

### One track

There is one way a program runs, and compiling is the first part of it.

```
1. written program          with sugar, colons, things left out
       |  desugar
2. core term                six elements, no types; every check is an application  T <| v
       |  run with what is known       rules D, B, S, E
3. residual program         everything that could be decided has been; it waits on a request
       |  answer it, run again         the same rules
4. result
```

- **One way to run.** A term is run until nothing more can run. There is no checker beside it. Input is a request to the host (section 11), so compiling is running before the host has answered anything; what cannot be decided is left in the residual program, inside the rest of the request it waits on.
- **Any number of times.** A residual program can be run again when an answer arrives, and again after that. Answering a request is applying its `k` to the reply, an ordinary application, so running, answering and running again gives what answering first and running once gives. With every answer present at compile time, the whole program runs away to its result.
- **A check is an application.** A type is a map that gives back what it accepts. Running a check at compile time has three outcomes: it gives the value back and disappears; it fails, which is a compile-time error; or it depends on an answer not yet there, and then it stays and the arrow around it names `Fail`.
- **What waits on an answer stays.** The reply to a request is not known until the request is answered. A check on it stays in the rest of the request, and is decided when the answer is applied.

**Types as maps.** A type is a core term. Each gives back what it accepts and fails otherwise. `Int`, `Unit`, `Less` and `IntAdd` are maps of the prelude, which the end of this section lists; `First` and `Second` build the two cases of a sum. A comparison such as `Less` does not fail: it says whether it holds with a case, `First` or `Second`, around the pair it compared. `Holds` is the check made of it: it gives back the pair when the comparison holds, and has no arm for when it does not.

```core-defs
Holds    = { v |> v, {} }
Small    = n |> ((a, b) |> a) <| (Holds <| (Less <| (Int <| n, 10)))
PairOf   = (A, B) |> ((a, b) |> (A <| a, B <| b))
EitherOf = (A, B) |> { a |> First <| (A <| a), b |> Second <| (B <| b) }
ArrowOf  = (A, B) |> (f |> (x |> B <| (f <| (A <| x))))
Tuple    = { z |> Unit, n |> PairOf <| (Int, Tuple <| n) }
```

A natural number, for reference:

```core-defs
Zero  = First <| ()
Succ  = n |> Second <| n
Two   = Succ <| (Succ <| Zero)
Three = Succ <| Two
Nat   = { z |> First <| (Unit <| z), n |> Second <| (Nat <| n) }
NatAdd = (a, b) |> { z |> b, n |> Succ <| (NatAdd <| (n, b)) } <| a
```

`t ⇒ r` says that `t` runs to what `r` runs to. `fails` means it fails. `WithInput <| f` asks the host for an `Int` and finishes with `f` of it; it is defined with the host (section 11). `then input = v` answers the request of the residual on the line above with the number `v` and runs the rest. Inside brackets a newline between items is a comma, as it is in the written language (section 2), and a line that ends in an arrow, `=` or `⇒` goes on with the next.

```core-runs
Nat <| Two                   ⇒  Two
Nat <| (Succ <| 7)           ⇒  fails
NatAdd <| (Two, Two)         ⇒  Succ <| (Succ <| Two)
WithInput <| Nat             ⇒  Second <| (Input <| Int, x |> Finish <| (Nat <| x))
  then input = 7             ⇒  fails
```

A product of maps works part by part; a sum of maps is a block; an arrow wraps a function so that what goes in and what comes out are both checked; a type computed from a value is a function that gives a map.

```core-runs
Small <| 3                                                ⇒  3
Small <| 30                                               ⇒  fails
Small <| ()                                               ⇒  fails
WithInput <| Small                                        ⇒
  Second <| (Input <| Int, x |> Finish <| (((a, b) |> a) <| (Holds <| (Less <| (Int <| x, 10)))))
  then input = 3                                          ⇒  Finish <| 3
  then input = 30                                         ⇒  fails
PairOf <| (Int, Small) <| (7, 3)                          ⇒  (7, 3)
WithInput <| (x |> PairOf <| (Int, Small) <| (x, 3))      ⇒
  Second <| (Input <| Int, x |> Finish <| (Int <| x, 3))
PairOf <| (Int, Small) <| (7, 30)                         ⇒  fails
EitherOf <| (Int, Unit) <| (Second <| ())                 ⇒  Second <| ()
Tuple <| Three <| (1, (2, (3, ())))                       ⇒  (1, (2, (3, ())))
Tuple <| Three <| (1, (2, ()))                            ⇒  fails
ArrowOf <| (Int, Small) <| (x |> IntAdd <| (x, 1)) <| 2   ⇒  3
ArrowOf <| (Int, Small) <| (x |> IntAdd <| (x, 1)) <| 20  ⇒  fails
```

A check on a reply waits for the answer: it stays in the rest of the request.

A function whose argument waits for an answer is still run inside: what its body can decide without the argument is decided.

```core-runs
WithInput <| (n |> (x |> IntAdd <| (1, 2)) <| (Small <| n))   ⇒  Second <| (
  Input <| Int
  n |> Finish <| ((x |> 3) <| (((a, b) |> a) <| (Holds <| (Less <| (Int <| n, 10)))))
)
  then input = 5                                              ⇒  Finish <| 3
  then input = 30                                             ⇒  fails
```

### Core

The core has one way to write each thing. Its equations are running rules only: the left side computes to the right side. An equation that says two spellings mean the same is not core; it marks a spelling the core does not have, and it lives in section 2.

**Terms**

```
x                     a name
p |> body             a function; p is a name or a product of names
{ f, g }              a function of a sum: a function for each case, in the sum's order
f <| v                application
(u, v)      ()        a product; the empty product
{}                    the empty sum
p = v |> body         a definition: v is named in body, and may use its own name
```

Six elements write all of it: a name, `|>`, `<|`, `( , )`, `{ , }` and `=`. The core has no colon. A term does not say what its slots hold; that is a relation between a term and a type, which the checker establishes. A sum's cases are told apart by their order, so the first function of a block is for the first case.

The colon's two uses are not core, and they are separate things:

- `x: T` tells the checker what a slot holds. It is an annotation, and belongs to elaboration.
- `A: x` names a case instead of counting to it. It is another spelling, and belongs to sugar.

A product has no items or several, never one. A function takes one value, which may be a product. A case is built by applying its name: `Num <| 7`.

**Running rules**

Two rules run a program:

```
D   p = v |> body           ≡  body, with the parts of v for the names in p;
                               inside v, those names still stand for v
B   { f, g } <| (K <| u)    ≡  the function at K's position, applied to u
```

Two relate forms:

```
S   (p |> body) <| v        ≡  p = v |> body      when v does not use p's names
E   x |> f <| x             ≡  f
```

S is "the two arrows meet": an open slot filled on the spot is a definition. But `=` is more than the meeting. In `(x |> body) <| v` the name is visible in `body` only; in `x = v |> body` it is visible in `v` as well. That is self-reference, and it cannot be written with the arrows alone in a way that finishes. D is therefore a fixed-point equation, and R1 below is what gives it exactly one solution. Other languages mark this with a word such as `rec`; here it is what `=` means.

B chooses and D substitutes; every application of a written function is S and then D. E says a function is nothing more than what it does when applied.

**Every step finishes**

A program reaches its result, or its next request, in finitely many steps. A definition may refer to itself in two cases only:

```
R1  an argument gets smaller       Sum = { [] |> 0, [head, ...tail] |> head + Sum[tail] }
R2  a request stands between       Chat = () |Read, Print> { line = Read[] |> Print[line] |> Chat[] }
```

Anything else is a compile-time error: `Forever = (n: Int) |> Forever[n + 1]` neither finishes nor asks. Under R2 a run may go on without end, as a stream does, but each turn of it ends by handing a request out, and whoever answers decides whether there is another. Counting an `Int` down to 0 is not R1, since nothing says it started above 0; it is written over a `Nat`, or with a test that it is positive.

In the core, an argument gets smaller in these ways:

- A part that B takes from it is smaller: a name bound by an arm of a block applied to the argument, or to a part of it.
- A part applied to a value is smaller too. In a request `(o, k)`, `k` is a part of the run, and `k <| w` is the rest of it; this is how `Sequence` and `Handle` walk a run.
- An `Int` gets smaller when a comparison bounds it on one side and the use steps it by a nonzero integer towards that bound. A comparison gives its pair as `First` when it holds and as `Second` when it does not, so the arm B picks for it knows a bound on each number of the pair: in `{ (m, z) |> …, w |> … } <| (Greater <| (n, 0))` the first arm has `m` above 0, and `IntSub <| (m, 1)` of that `m` is smaller. The second arm has the opposite bound, `w` at most 0. `Holds` passes the bound of the first arm on. The bound is a fixed value, or another place of the argument that the use passes on unchanged. The use steps the number the comparison gave, not the name compared: the bound is known of the number the arm was given.

- An `Int` also gets smaller when the use divides it by an integer of at least 2 and a comparison bounds it below by a number of at least 1: `IntDiv <| (m, 10)` of an `m` that is at least 10 is smaller. Below 1 it is not, since `IntDiv <| (0, 2)` is 0 again.

Where the argument is a product, its places may get smaller in turn. There must be an order of measures in which each use makes one smaller and passes on unchanged the places of those that come before it. `refused` means the term is a compile-time error and does not run.

A request stands between when the use is inside the `k` of a request, `Second <| (o, k)`. The request may be written out, or reached by running the definition first with its own name left alone, as `Sequence <| (Perform <| o, rest)` runs to `Second <| (o, w |> rest <| w)`. The definition is run for this as it runs once its functions are applied: each function in it, and each arm of a case not yet decided, is run as far as its first request, so a request that another definition needing R2 gives there is reached. The `k` of a request is left as it is, since every use in it is behind that request already. Every other use must make the argument smaller.

A program is run before all of it is known: inside a function before its argument is given, and so inside the `k` of a request before the answer. A use of a definition's own name may therefore meet an argument that is partly names, and one rule says when it is unfolded.

The places of the argument that a definition descends on are those where one of its uses takes a part, those where one steps or divides an `Int`, and those where the bound of such a step stands. A place is known in an argument unless a name stands there, or stands where a pair holding that place would be. A definition that uses its own name is unfolded on an argument exactly when the argument is a value, with nothing in it still waiting to run, and every place the definition descends on is known in it. Every unfolding then uses up something finite that is there: a case or a pair a part is taken from, or a step of a number towards its bound. A use that meets a name at one of those places is not unfolded. It stays in the residual program as the call it is, and is unfolded when the name is given. A place the definition only passes on may hold a name. Where that name decides a case, the use is unfolded in each arm of the case, so the residual program holds the unfolding once for each way the case may go.

A use behind a request uses up an answer, and this is the one exception. Inside a function whose argument is not yet given no answer has arrived, and the `k` of a request is such a function. So a definition that needs R2 is not unfolded inside a function, applied or not: each unfolding would give another request, and nothing answers them before the program runs. It is unfolded once the function is applied and the run reaches it, which for `k` is when the request is answered, so each answer runs one turn. The exception is for every function and not for `k` alone, because a handler may hand the rest of a run on inside a function of its own, and nothing in that function tells it from another. So a run that a handler in the same function would have ended is held there too, until the function is applied. The effects section below has examples.

`Times` adds `a` up once for each `Succ` of a natural number: it descends on the second place and passes the first on. `SumTo` descends on its whole argument, an `Int` stepped down to 0.

```core-defs
Times = (a, n) |> { z |> 0, m |> IntAdd <| (a, Times <| (a, m)) } <| n
SumTo = n |> {
  (m, z) |> IntAdd <| (m, SumTo <| (IntSub <| (m, 1)))
  w |> 0
} <| (Greater <| (n, 0))
```

Where the number of times is a name the call stays, and it runs when the name is given. Where one `Succ` is known, one unfolding is made. The first place is not descended on, so it may be a name while the whole of the second is used up.

```core-runs
n |> Times <| (3, n)                  ⇒  n |> Times <| (3, n)
(n |> Times <| (3, n)) <| Two         ⇒  6
n |> Times <| (3, Succ <| n)          ⇒  n |> IntAdd <| (3, Times <| (3, n))
WithInput <| (a |> Times <| (a, Two))  ⇒
  Second <| (Input <| Int, a |> Finish <| (IntAdd <| (a, IntAdd <| (a, 0))))
  then input = 5                      ⇒  Finish <| 10
WithInput <| SumTo                    ⇒  Second <| (Input <| Int, n |> Finish <| (SumTo <| n))
  then input = 4                      ⇒  Finish <| 10
  then input = -4                     ⇒  Finish <| 0
```

```core-runs
Forever = (n |> Forever <| (IntAdd <| (n, 1))) |> Forever <| 0  ⇒  refused
Down = (n |> Down <| (IntSub <| (n, 1))) |> Down <| 3           ⇒  refused
Sum = (n |> {
  (m, z) |> IntAdd <| (m, Sum <| (IntSub <| (m, 1)))
  w |> 0
} <| (Greater <| (n, 0))) |> Sum <| 4  ⇒  10
Sum = (n |> {
  (m, z) |> IntAdd <| (m, Sum <| (IntSub <| (n, 1)))
  w |> 0
} <| (Greater <| (n, 0))) |> Sum <| 4  ⇒  refused
Count = { z |> 0, n |> IntAdd <| (1, Count <| n) } |> Count <| Three  ⇒  3
Bits = (n |> {
  (m, z) |> IntAdd <| (1, Bits <| (IntDiv <| (m, 2)))
  w |> 0
} <| (AtLeast <| (n, 1))) |> Bits <| 8  ⇒  4
Bits = (n |> {
  (m, z) |> IntAdd <| (1, Bits <| (IntDiv <| (m, 2)))
  w |> 0
} <| (AtLeast <| (n, 0))) |> Bits <| 8  ⇒  refused
Bits = (n |> {
  (m, z) |> IntAdd <| (1, Bits <| (IntDiv <| (m, 1)))
  w |> 0
} <| (AtLeast <| (n, 1))) |> Bits <| 8  ⇒  refused
Ack = ((m, n) |> {
  z |> Succ <| n
  k |> {
    z |> Ack <| (k, Succ <| Zero)
    j |> Ack <| (k, Ack <| (m, j))
  } <| n
} <| m) |> Ack <| (Two, Two)  ⇒  NatAdd <| (Three, Succ <| Three)
```

**One universe**

`Type` is the only universe that is written. `A: Type` says that `A` is a type; `Type` is not itself a member of `Type`.

```
Same = (A: Type) |> (x: A) |> x                      a slot that holds a type
List = (T: Type) |> { Nil: (), Cons: (T, List[T]) }  a function from types to types
Pick = { Even: () |> Nat, Odd: () |> List[Nat] }     a type computed from a value
Tagged = (p: Parity, value: Pick[p])                 a column's type from an earlier column
Eq = (T: Type, eq: ((T, T) |> Coin))                 a record that holds a type
```

Refused, each at compile time:

```
Same[A = Type, Int]              Type as a slot's value
[Int, Text]                      types stored in data
Eq: Type = (T: Type, ...)        a record that holds a type is not a Type; its signature is left out
List[Eq]
(f: ((A: Type) |> (x: A) |> A)) |> (f[1], f["a"])   an argument that must stay generic inside
```

This is what keeps "every step finishes" true: with `Type` a member of itself, programs that never finish can be written.

**Stages are not a product**

```
Plus   = (a: Int, b: Int) |> a + b          takes a pair
PlusTo = (a: Int) |> (b: Int) |> a + b      takes a, gives a function

Plus <| (1, 2)        3
PlusTo <| 1 <| 2      3
PlusTo <| 1           a function waiting for b
Plus <| 1             an error: expected (Int, Int)
```

(A × B) → C ≅ A → (B → C) relates two types; it is not an equation between programs, like the law for sums below. Every arrow may carry a row, so a stage is a place where something can happen: `(a) |Print> (b) |> body` prints before `b` is given, and no function of a pair does that. Partial application is therefore written: in stages, or as `b |> Plus <| (1, b)`.

**Two laws that relate types, not programs**

```
(A × B) → C  ≅  A → (B → C)
(A + B) → C  ≅  (A → C) × (B → C)
```

### Effects, defined in the core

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
WithInput <| (n |> Handle <| (AddTen, Perform <| n))           ⇒
  Second <| (Input <| Int, n |> Finish <| ((x |> x) <| (IntAdd <| (n, 10))))
  then input = 5                                               ⇒  Finish <| 15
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

**Tests**

```
x: T     on a known x      holds, and x is a T from here; or fails
a == b                     holds, or fails
```

**A function is a type.** On a known value the colon applies a function and keeps the value:

```
T1  x: f     on a known x   ≡  _ = f <| x |> x
```

So every function is a type: the values on which it does not fail. For a test, which gives back what it tested, T1 is `f <| x` itself. `Small = (n: Int) |Fail> (n < 10) |> n` is the type of small integers, and `x: Small` holds or fails.

The colon has two uses. Before a value exists, `x: T` on a slot classifies and is checked at compile time. On a known value it is T1. Where the compiler can see that `x` is already a `T`, T1 costs nothing; where it cannot, the test runs and the arrow around it names `Fail`.

`Type` is then the functions whose members the compiler can decide without running them: the prelude types and the sums, products and arrows built from them.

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

### Elaboration

What is fixed by the rest may be left out. These are not equations of the core: they relate what is written to the core program it stands for.

```
I1  f[v]                    ≡  f <| T <| v       when f = (A: Type) |> (x: A) |> … and v: T
I2  x = v                   ≡  x: T = v          when v: T
I3  A  in a header          ≡  A: Type           when A stands after a colon
I4  E  in a header          ≡  E: Effect         when E stands inside an arrow
```

A generic is a stage of its own, a function of a type that gives a function of values. I1 says a stage that the later ones fix is applied for you. `Same[A = Int, 1]` writes that stage by name. In `(A: Type, x: A) |> x` the type is an item of a pair and is always written.

`(A: Type, x: A)` is a dependent product: once `x` is given, `A` has one possible value. The core has every slot written; these four say when the writing may be dropped, and inference is the relation from what is written to the core. A slot that nothing fixes must be written, and leaving it out is a compile-time error.

### The prelude

The prelude is what every program starts with: integers, the maps the interpreter gives, and a library written in the core. The library is not part of this specification; the sugar of section 2 names some of its functions.

**Integers.** An integer is written `42` or `-3`. Integers have no bound: no sum or product overflows, so `IntAdd` and `IntMul` are associative and commutative, and running early may group and order them as it likes without changing a result. The integer is the only data the interpreter gives; everything else is built from it with products and sums.

**Given maps.** Each accepts what is listed and fails on anything else.

```
Int         an Int        gives it back
Unit        ()            gives it back
First       any value     the first case of a sum
Second      any value     the second case of a sum
IntAdd      (Int, Int)    the sum
IntSub      (Int, Int)    the left less the right
IntMul      (Int, Int)    the product
IntDiv      (Int, Int)    the left divided by the right, rounded so that the remainder is not negative; fails when the right is 0
IntMod      (Int, Int)    that remainder: at least 0 and less than the size of the right; fails when the right is 0
Less        (Int, Int)    First <| the pair when the left is less than the right, else Second <| the pair
Greater     (Int, Int)    First <| the pair when the left is greater than the right, else Second <| the pair
AtMost      (Int, Int)    First <| the pair when the left is at most the right, else Second <| the pair
AtLeast     (Int, Int)    First <| the pair when the left is at least the right, else Second <| the pair
Equal       (Int, Int)    First <| the pair when the two are the same, else Second <| the pair
Differ      (Int, Int)    First <| the pair when the two are not the same, else Second <| the pair
```

The comparisons, `Less` to `Differ`, never fail on two `Int`s: each gives back the pair it was given, as `First` when it holds and as `Second` when it does not, so a block can choose on it. A check is made of one with `Holds`, and a check on one number against a bound takes the number out of the pair, as `Small` does. A map whose argument waits for an answer waits with it.

```core-runs
IntSub <| (7, 10)                 ⇒  -3
IntMul <| (6, 7)                  ⇒  42
IntDiv <| (7, 2)                  ⇒  3
IntMod <| (7, 2)                  ⇒  1
IntDiv <| (-7, 2)                 ⇒  -4
IntMod <| (-7, 2)                 ⇒  1
IntDiv <| (7, -2)                 ⇒  -3
IntMod <| (7, -2)                 ⇒  1
IntDiv <| (7, 0)                  ⇒  fails
Greater <| (5, 3)                 ⇒  First <| (5, 3)
Greater <| (3, 5)                 ⇒  Second <| (3, 5)
AtMost <| (3, 3)                  ⇒  First <| (3, 3)
AtLeast <| (2, 3)                 ⇒  Second <| (2, 3)
Equal <| (4, 4)                   ⇒  First <| (4, 4)
Equal <| ((), 4)                  ⇒  fails
Differ <| (4, 5)                  ⇒  First <| (4, 5)
Differ <| (4, 4)                  ⇒  Second <| (4, 4)
Holds <| (Less <| (1, 2))         ⇒  (1, 2)
Holds <| (Less <| (2, 1))         ⇒  fails
IntMul <| (99999999999, 99999999999)   ⇒  9999999999800000000001
WithInput <| (n |> Equal <| (n, 4))   ⇒  Second <| (Input <| Int, n |> Finish <| (Equal <| (n, 4)))
  then input = 4                      ⇒  Finish <| (First <| (4, 4))
  then input = 5                      ⇒  Finish <| (Second <| (5, 4))
```

**Lists and texts.** A list is `First <| ()` when it is empty and `Second <| (head, tail)` otherwise. A character is a Unicode code point, an `Int` from 0 to 1114111, and a text is a list of characters. A byte is an `Int` from 0 to 255.

```core-runs
"ab"   ⇒  Second <| (97, Second <| (98, First <| ()))
```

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

## 2. The sugar, by equation

A pattern mirrors how a type is declared: a name, or a case's atom. Nothing that builds a value is read backwards. Every other way of writing a pattern, and every operator, is an abbreviation with an equation of its own. The left side is what is written; the right side is the core it stands for.

**Other spellings of the core.** None of these needs a type to rewrite.

```
(x)                         ≡  x                      parentheses around one thing group
{x}                         ≡  x
f[v]                        ≡  f <| v                 brackets apply
f[u, v]                     ≡  f <| (u, v)
x <| v                      ≡  x = v                  filling a slot from outside is giving it
{ A: (x), B: (y) } |> body  ≡  { A: (x) |> body, B: (y) |> body }
```

The atom's four endings are these spellings side by side: `x: T` a slot, `x: T |> body` left open, `x: T = v` given here, `x: T <| v` filled from outside.

**Writing**

```
a newline between items     ≡  a comma
x |> body                   ≡  (x) |> body
t |> rest     t a test       ≡  (t) |> rest
x: T |> body                ≡  (x: T) |> body
f[u, v]                     ≡  f <| (u, v)
f[u, v]                     ≡  f[a = u, b = v]        for a header (a, b)
F[1]                        ≡  F[A = Int, 1]          a generic is inferred
```

**Lists.** `List` is declared `{ Nil: (), Cons: (head: T, tail: List[T]) }`.

```
[]                          ≡  Nil[]
[a, b]                      ≡  Cons[a, Cons[b, Nil[]]]
[a, ...xs]                  ≡  Cons[a, xs]
[...xs, ...ys]              ≡  Append[xs, ys]

[] |> p                     ≡  Nil: () |> p
[x, ...rest] |> p           ≡  Cons: (x, rest) |> p
[a, b] |> p                 ≡  Cons: (a, Cons: (b, Nil: ())) |> p
```

**Values and types where a pattern stands**

```
0 |> p                      ≡  n |> (n == 0) |> p
x: T |> p     x known        ≡  (x: T) |> p            a test, and x is a T in p
T |> p                      ≡  _: T |> p
(Zero: (), b) |> p          ≡  (a, b) |> Zero: () = a |> p
```

**Cases**

```
A: (x) = A[u] |> p          ≡  x = u |> p
A: (x) = B[u] |> p          fails, as a test does
A: (B: (y)) |> p            ≡  A: (x) |> B: (y) = x |> p
A: x                        ≡  A: (x)
```

**Arms**

```
{ A } |> { B }  <| v        ≡  { A } <| v,  or if no arm of A holds,  { B } <| v
{ A } |> b                  ≡  { A } |> { _ |> b }
F = { A: (x) |> p, … }      ≡  F = (e: T) |> { A: (x) |> p, … } <| e
```

**Operators.** Each is a function of the prelude, written between its arguments.

```
a + b      ≡  IntAdd[a, b]         a == b     ≡  Test[Equal[a, b]]
a - b      ≡  IntSub[a, b]         a != b     ≡  Test[Differ[a, b]]
a * b      ≡  IntMul[a, b]         a < b      ≡  Test[Less[a, b]]
-3         ≡  the number           a > b      ≡  Test[Greater[a, b]]
!t         ≡  Not[() |Fail> t]     a <= b     ≡  Test[AtMost[a, b]]
                                   a >= b     ≡  Test[AtLeast[a, b]]
```

Written between its arguments, a comparison is a test: it gives back the pair it compared, or performs `Fail`. `Not` holds exactly when its test fails.

**Text**

```
"ab"                        ≡  [97, 98]                 the list of its code points
"a \(x) b"                  ≡  TextJoin[["a ", x, " b"]]
```

**Effects**

```
|>                          ≡  |E> with nothing in E
Op[u] |> rest               ≡  _ = Op[u] |> rest
A: (x) |E> p    in a block   ≡  the row E, for that arm, added to the one around it
|Set> where Set: Type = { P, Q }   ≡  |P, Q>
Op: u |> a      Op an operation  ≡  (Op: u, k) |> k[a]
```

An arm that names an operation without `k` answers it, and the rest of the run goes on at once with the answer. An arm that does anything else with the rest names `k`: it drops it, keeps it for later, or resumes it with more state.

**Definitions**

```
F: (T) = v                  ≡  F = v, checked against T
a file                      ≡  the product of its definitions
```

What is left when all of this is expanded, and elaboration and the effects are restated by their equations, is the core of section 1: its six elements. Operators and comparisons, `==` among them, are prelude functions and are applied like any other.

## 3. The atom

- **`:` says what a slot holds.** `c: Text`. On a name already known it is a test, and on a union it narrows.
- **`=` gives the value here.** `c: Text = TextFirst[cs]`, or `c = TextFirst[cs]` with the type inferred. In a call it names a column: `Same[A = Int, 1]`. Giving a value to a name that already has one is an error that points to `==`.
- **`|>` leaves the slot open.** `c: Text |> body` is a function of `c`.
- **`<|` fills a slot from outside.** `m: Int <| n + 1` is `m: Int = n + 1`.
- **`==` asks whether two values are the same.** It is a comparison, like `<`.

The atom ends before any arrow. So `v: Nat |> v` is a function of a typed `v`, and a function type is grouped:

```
Apply = (k: ((n: Int) |> Int), x: Int) |> k[x]
Head: ((xs: List[Int]) |> Int) = { … }
```

Signatures are optional, and results are inferred across recursion, so most definitions have none.

## 4. The brackets

- `( )` is a product: all of its atoms hold. A product header takes them together and one arrow follows it.
- `{ }` is a sum: one of its atoms holds. A sum header has an arrow inside each case.
- `[ ]` applies, and only applies. `Num[7]` builds a value. Standing alone, `[a, b]` is a list.

```
Clamp = (lo: Int, hi: Int, n: Int) |Fail> (lo <= hi) |> {
  (n < lo) |> lo
  (n > hi) |> hi
  (n >= lo, n <= hi) |> n
}
```

Newlines separate items the way commas do. A chain is a header, then stages, then a body: a test or a binding followed by another arrow is a stage, and a stage that fails makes its arm fail, so the next one runs.

## 5. Cases

A case is written the way its type declares it, and a function out of a sum mirrors the type, label for label:

```
Expr: Type = {
  Num: (n: Int)
  Var: (name: Text)
  Add: (a: Expr, b: Expr)
  Sub: (a: Expr, b: Expr)
}

Eval = {
  Num: n |> n
  Var: name |Lookup> Lookup[name]
  Add: (a, b) |Fail, Lookup> Eval[a] + Eval[b]
  Sub: (a, b) |Fail, Lookup> Minus[Eval[a], Eval[b]]
}
```

- An arm is a case's atom, then the arrow: the same shape as a header.
- Since `(x)` is `x`, a case with one part is `Num: n`, and one with several is `Add: (a, b)`.
- Cases nest: `{ Add: (Num: n, _) |> n } |> 0`.
- Several columns are matched together by position: `(Zero: (), b) |> b`.
- Filled, a case takes a value apart, and fails if it is another case: `Add: (a, b) = e |> a`.
- Lists and literals are matched as they are written: `[] |> 0`, `[x, ...rest] |> x`.
- `{ arms } <| v` feeds a value in, and `{ … } |> { … }` means "otherwise".

A header states what arms share, once. A function with nothing to share is its arms alone, as `Eval` is.

## 6. Effects

An effect is a third part of a function type, beside what goes in and what comes out. It sits inside the arrow: `(a) |E> b`. `|>` is the same arrow with nothing inside.

**An effect is taken in through an arrow before it is used.** To perform an operation, or to call a function that performs one, an arrow around the call names it. Inside an arrow with nothing in it only pure functions can be called. A function that does not cover its input names `Fail`. Leaving either out is a compile-time error at the line that needs it.

Every arrow is the same kind of thing, on a definition, on an arm or on a function written inline. A row covers everything to its right, and an inner arrow adds to the ones around it. In `Eval` above, the `Num` arm is pure and says so by saying nothing.

**Handlers.** A handler interprets T(B) = B + F(T(B)): one arm for each operation and one for the finished value, which is B itself and so has no label. It is a block of arms like any function out of a sum.

```
Lookup: Effect = { Lookup: (name: Text) |> Int }
Minus = (x: Int, y: Int) |Fail> (x >= y) |> x - y
Env = {
  Lookup: name |> TextLength[name]
  v: Int |> v
}
Run = (e: Expr) |Fail> Env <Lookup| Eval[e]
```

An effect with several operations is one sum, and its name stands for all of them in a row:

```
Co: Effect = {
  Yield: () |> ()
  Say: (line: Text) |> ()
  Spawn: (task: Task) |> ()
}
Task: Type = (name: Text, run: (() |Co> ()))
```

By E3 a computation can also be taken apart without `<E|`, one step at a time, as the sum it is. Here `k` gives a computation that may ask again, so its row is written:

```
Steps = {
  (name, (Yield: (), k: (() |Co> ()))) |> Paused[Task[name, k]]
  (name, (Say: line, k: (() |Co> ()))) |> Said[line, Task[name, k]]
  (_, v: ()) |> Done[]
}
```

`h <E| c` runs `c` under `h`, which answers `E`. `Env` answers `Lookup` and goes on, so its arm leaves `k` out; `Steps` keeps the rest of the run, so it names `k`. Handling is deep: `k` resumes the rest of `c` under the same handler. `Run` answers `Lookup`, so only `Fail` is left on its arrow.

An effect generic has the kind `Effect`. A pure function fits wherever an effectful one is expected, so `Map` is written once and there is no function colouring:

```
Map: ((A: Type, E: Effect, B: Type)
  |> (f: ((A) |E> B), xs: List[A])
  |E> List[B]) = { … }
```

Calls to operations are written bare. Products evaluate left to right, which fixes where a computation pauses.

**Handlers that carry state.** Handlers that carry state need no new equation. By E3 a computation is a sum, so a handler with state is a recursive function over that sum with one more column:

```
Counting = {
  (next, (Fresh: (), k: ((Int) |Fresh, E> R))) |> Counting[next + 1, () |Fresh, E> k[next]]
  (_, v: R) |> v
}
```

`h <E| c` is the special case with no extra column, where the function passed along is always `h` itself.

## 7. Tests

The language has no Booleans. A test holds or fails.

- A comparison: `(a == b)`, `(n < lo)`.
- A colon on a known name: `x: Int |> x + 1`.
- A filled case: `Add: (a, b) = e`.
- A function that fails, or gives back what it tested: `IsDigit: ((c: Text) |Fail> Text)`.
- `!` turns a test around.

Where a flag would choose between two behaviours, pass the behaviour by name, or write two functions for the two states.

## 8. Precedence

Tightest first:

```
[ ]   *   +  -   :  =   comparisons   |>  <|   ,
```

- `+`, `-` and `*` are sugar for `IntAdd`, `IntSub` and `IntMul`. A `-` directly before a digit is a negative number.
- `:` and `=` take one operand on each side.
- Comparisons print in parentheses beside an arrow: `(n < lo) |> lo`.
- `|E>` is a bar, names, then `>`. `<E|` is `<` tight against its names. A space after `<` matters: `n < lo |Fail> x` is a comparison.

## 9. Modules

A file is a module: a product of definitions, `Name = value`. Its leading names embed other modules, and a body after the definitions is the program:

```
(Prelude, Ex) |> { (Kindly[3], Next[4]) }
```

`Run` on `Sub[Add[Num[7], Var["abc"]], Num[2]]` gives 8.

## 10. Principles

- **The equations are the constraint.** A construct that breaks one is wrong, or is written down as an exception.
- **Errors at compile time.** Coverage, effects, narrowing and rebinding are checked before anything runs, and an error names the fix.
- **No keywords.** Meaning comes from the atom, the arrows and the brackets.
- **Few brackets.** Precedence was chosen by counting what each choice costs in the real programs.
- **A signature describes; it never changes what a body means.**

- **No compatibility with earlier syntax, under any circumstances.** When a form changes, the old one stops being read. Nothing is kept to ease a transition.

## 11. The host

The host is what runs a program: the implementation, or the interface between the language and it. It is not part of the core. A program is a run (E3), finished or a request, and the host answers the requests that reach it with its own effect:

```
Host: Effect = {
  Input: (T: Type) |> T
  Print: (line: Bytes) |> ()
  Read: (path: Text) |> Bytes
  Write: (path: Text, bytes: Bytes) |> ()
}
```

`Bytes` is a list of bytes and `Text` a list of characters. In the core the four operations are the cases of that sum, in its order:

```core-defs
Input     = T |> First <| T
Print     = line |> Second <| (First <| line)
Read      = path |> Second <| (Second <| (First <| path))
Write     = (path, bytes) |> Second <| (Second <| (Second <| (path, bytes)))
WithInput = f |> Sequence <| (Perform <| (Input <| Int), x |> Finish <| (f <| x))
```

- `Input <| T` asks for a value of type `T`. The host answers with `T <| v`: the reply is checked by the type the request names, and that check is an application like any other. For now the host has only `Int`s to give.
- `Print` writes a line. `Read` gives the bytes of a file and fails when it is not there. `Write` replaces them, or makes the file. An argument that is not what the operation takes fails.
- The host reads and writes bytes and nothing else. What the bytes mean is a function written in the core.
- A handler of the program can answer these operations itself, and then the host never sees them.

**Running early.** Input needs nothing of its own in the core. A program that needs input performs `Input`, and running it stops at that request with what could be decided already done inside `k`: that is the residual program. Answering is applying `k` to the reply, and the program runs on. Since the order in which steps are taken does not matter, answering a residual gives what answering the program before running it gives.

`host t ⇒ r` runs `t` with the host answering its requests and says what it ends with: `r` when it finishes with `r`, `fails` when it fails, or the request it stopped at when the host has no answer for it. The lines under it give the host what it starts with and say what it must have done: `input v` is the next answer to an input request, `file "p" = "t"` is a file there at the start, holding the text in UTF-8, `prints "line"` lists the lines printed, all of them and in order, and `wrote "p" = "t"` says a file holds that text in UTF-8 at the end.

```core-runs
WithInput <| Int                       ⇒
  Second <| (Input <| Int, x |> Finish <| (Int <| x))
  then input = 7                       ⇒  Finish <| 7
host WithInput <| Int                  ⇒
  Second <| (Input <| Int, x |> Finish <| (Int <| x))
host WithInput <| Small                ⇒  3
  input 3
host WithInput <| Small                ⇒  fails
  input 30
host Perform <| (Print <| "hi")        ⇒  ()
  prints "hi"
host Perform <| (Print <| 5)           ⇒  fails
host Perform <| (Read <| "a.txt")      ⇒  fails
host Sequence <| (
  Perform <| (Read <| "a.txt")
  b |> Perform <| (Write <| ("b.txt", b))
)  ⇒  ()
  file "a.txt" = "naïve €5"
  wrote "b.txt" = "naïve €5"
Handle <| (Quiet, Perform <| (Print <| "hi"))   ⇒  ()
```
