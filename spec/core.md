# Core

The language is defined in layers, and this is the first: the core. The others are restated into it. Effects are definitions in the core. The host answers the requests a program hands out. Elaboration fills in what a written program leaves out, and sugar is notation; both are rewritten into the layers before them. Only the core's equations are taken as given.

Nothing in this layer uses a colon, a bracket that applies, an operator or a row.

## Elements

```
x                     a name
p |> body             a function; p is a name or a product of names
{ f, g }              a function of a sum: a function for each case, in the sum's order
f <| v                application
(u, v)      ()        a product; the empty product
{}                    the empty sum
p = v |> body         a definition: v is named in body, and may use its own name
```

Six elements write all of it: a name, `|>`, `<|`, `( , )`, `{ , }` and `=`. The core has no colon, no brackets that apply, no operators and no rows. A term does not say what its slots hold. A sum's cases are told apart by their order, so the first function of a block is for the first case.

A product has no items or several, never one. A function takes one value, which may be a product. A case is built by applying its name: `Num <| 7`.

## Given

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

The comparisons, `Less` to `Differ`, never fail on two `Int`s: each gives back the pair it was given, as `First` when it holds and as `Second` when it does not, so a block can choose on it. A check is made of one with `Holds`, and a check on one number against a bound takes the number out of the pair, as `Small` does. A map whose argument is a name waits until the name is given.

## Equations

`≡` means the two sides are the same program.

Three rules run a program:

```
D   p = v |> body           ≡  body, with the parts of v for the names in p;
                               inside v, those names still stand for v
B   { f, g } <| (K <| u)    ≡  the function at K's position, applied to u
K   T <| x                  ≡  x, when x is known to have passed the check T
```

Two relate forms:

```
S   (p |> body) <| v        ≡  p = v |> body      when v does not use p's names
E   x |> f <| x             ≡  f
```

S is "the two arrows meet": an open slot filled on the spot is a definition. But `=` is more than the meeting. In `(x |> body) <| v` the name is visible in `body` only; in `x = v |> body` it is visible in `v` as well. That is self-reference, and it cannot be written with the arrows alone in a way that finishes. D is therefore a fixed-point equation, and R1 below is what gives it exactly one solution. Other languages mark this with a word such as `rec`; here it is what `=` means.

B chooses and D substitutes; every application of a written function is S and then D. E says a function is nothing more than what it does when applied. K folds a check away with what is known of a name, described below.

An application outside what a function accepts fails, and a term one of whose parts fails fails.

A definition may use its own name in two cases only:

```
R1  an argument gets smaller
R2  a request stands between
```

## Examples

`t ⇒ r` says that `t` runs to what `r` runs to. `fails` means it fails, and `refused` that the term is a compile-time error and does not run. Inside brackets a newline between items is a comma, and a line that ends in an arrow, `=` or `⇒` goes on with the next.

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
```

## Running

There is one way a program runs, and compiling is the first part of it.

```
1. written program          with sugar, colons, things left out
       |  desugar
2. core term                six elements, no types; every check is an application  T <| v
       |  run with what is known       rules D, B, K, S, E
3. residual program         everything that could be decided has been; it waits on a request
       |  answer it, run again         the same rules
4. result
```

- **One way to run.** A term is run until nothing more can run. There is no checker beside it. Input is a request to the host, so compiling is running before the host has answered anything; what cannot be decided is left in the residual program, inside the rest of the request it waits on.
- **Any number of times.** A residual program can be run again when an answer arrives, and again after that. Answering a request is applying its `k` to the reply, an ordinary application, so running, answering and running again gives what answering first and running once gives. With every answer present at compile time, the whole program runs away to its result.
- **A check is an application.** A type is a map that gives back what it accepts. Running a check at compile time has four outcomes: it gives the value back and disappears; it fails, which is a compile-time error; it is applied to a name already known to have passed it, and gives the name back and disappears before the value is there; or it depends on an answer not yet there, and then it stays and the arrow around it names `Fail`.
- **What waits on an answer stays.** The reply to a request is not known until the request is answered. A check on it that it is known to have passed gives it back before the answer comes. Any other check on it stays in the rest of the request, and is decided when the answer is applied.

## What is known of a name

Running is folding what can be decided with what is known at the time. What is known of a name is the checks that have been applied to what it is bound to. The checks are the given maps that give back what they accept: `Int` and `Unit`.

In `(x |> body) <| e`, the argument `e` has passed the check `T` when it is `T <| u` for some `u`, when it is a value that `T` gives back, such as a literal for `Int`, `()` for `Unit` or a name already known to have passed `T`, or when it fails, since the application then fails whatever `body` does. Inside `body`, `x` is known to have passed every check that `e` has passed.

A check a name has already passed gives the name back: that is K. It is ordinary running, and it does not wait for the value. While `e` still waits on a name or an answer, `body` is run, and a check on `x` in it is folded away; once `e` is a value it has passed the check, so the result is the same as checking the value. A name bound any other way, by a function not applied, by a product of names, by an arm of a block or by a definition, has nothing known of it.

```core-runs
y |> (x |> (Int <| x, Int <| x)) <| (Int <| y)          ⇒  y |> (x |> (x, x)) <| (Int <| y)
(y |> (x |> (Int <| x, Int <| x)) <| (Int <| y)) <| 5   ⇒  (5, 5)
(y |> (x |> (Int <| x, Int <| x)) <| (Int <| y)) <| ()  ⇒  fails
y |> (x |> (z |> Int <| z) <| x) <| (Int <| y)          ⇒  y |> (x |> x) <| (Int <| y)
y |> (x |> (Int <| x, Unit <| x)) <| (Int <| y)         ⇒  y |> (x |> (x, Unit <| x)) <| (Int <| y)
y |> (x |> (Int <| x, Int <| x)) <| y                   ⇒  y |> (Int <| y, Int <| y)
y |> (x |> Int <| x) <| (Unit <| y)                     ⇒  y |> (x |> Int <| x) <| (Unit <| y)
```

## Recursion

A program reaches its result, or its next request, in finitely many steps. A definition may refer to itself in two cases only:

```
R1  an argument gets smaller       Count = { z |> 0, n |> IntAdd <| (1, Count <| n) }
R2  a request stands between       Ticks = n |> Second <| (n, w |> Ticks <| w)
```

Anything else is a compile-time error: `Forever = n |> Forever <| (IntAdd <| (n, 1))` neither finishes nor asks. Under R2 a run may go on without end, as a stream does, but each turn of it ends by handing a request out, and whoever answers decides whether there is another. Counting an `Int` down to 0 is not R1, since nothing says it started above 0; it is written over a `Nat`, or with a test that it is positive.

In the core, an argument gets smaller in these ways:

- A part that B takes from it is smaller: a name bound by an arm of a block applied to the argument, or to a part of it.
- A part applied to a value is smaller too. In a request `(o, k)`, `k` is a part of the run, and `k <| w` is the rest of it; this is how `Sequence` and `Handle` walk a run.
- An `Int` gets smaller when a comparison bounds it on one side and the use steps it by a nonzero integer towards that bound. A comparison gives its pair as `First` when it holds and as `Second` when it does not, so the arm B picks for it knows a bound on each number of the pair: in `{ (m, z) |> …, w |> … } <| (Greater <| (n, 0))` the first arm has `m` above 0, and `IntSub <| (m, 1)` of that `m` is smaller. The second arm has the opposite bound, `w` at most 0. `Holds` passes the bound of the first arm on. The bound is a fixed value, or another place of the argument that the use passes on unchanged. The use steps the number the comparison gave, not the name compared: the bound is known of the number the arm was given.

- An `Int` also gets smaller when the use divides it by an integer of at least 2 and a comparison bounds it below by a number of at least 1: `IntDiv <| (m, 10)` of an `m` that is at least 10 is smaller. Below 1 it is not, since `IntDiv <| (0, 2)` is 0 again.

Where the argument is a product, its places may get smaller in turn. There must be an order of measures in which each use makes one smaller and passes on unchanged the places of those that come before it. `refused` means the term is a compile-time error and does not run.

A request is `Second <| (o, k)`: an operation beside `k`, a function that is the rest of the run. A request stands between when the use is inside the `k` of a request. The request may be written out, or reached by running the definition first with its own name left alone, as `Sequence <| (Perform <| o, rest)` runs to `Second <| (o, w |> rest <| w)`. The definition is run for this as it runs once its functions are applied: each function in it, and each arm of a case not yet decided, is run as far as its first request, so a request that another definition needing R2 gives there is reached. The `k` of a request is left as it is, since every use in it is behind that request already. Every other use must make the argument smaller.

A program is run before all of it is known: inside a function before its argument is given, and so inside the `k` of a request before the answer. A use of a definition's own name may therefore meet an argument that is partly names, and one rule says when it is unfolded.

The places of the argument that a definition descends on are those where one of its uses takes a part, those where one steps or divides an `Int`, and those where the bound of such a step stands. A place is known in an argument unless a name stands there, or stands where a pair holding that place would be. A definition that uses its own name is unfolded on an argument exactly when the argument is a value, with nothing in it still waiting to run, and every place the definition descends on is known in it. Every unfolding then uses up something finite that is there: a case or a pair a part is taken from, or a step of a number towards its bound. A use that meets a name at one of those places is not unfolded. It stays in the residual program as the call it is, and is unfolded when the name is given. A place the definition only passes on may hold a name. Where that name decides a case, the use is unfolded in each arm of the case, so the residual program holds the unfolding once for each way the case may go.

A use behind a request uses up an answer, and this is the one exception. Inside a function whose argument is not yet given no answer has arrived, and the `k` of a request is such a function. So a definition that needs R2 is not unfolded inside a function, applied or not: each unfolding would give another request, and nothing answers them before the program runs. It is unfolded once the function is applied and the run reaches it, which for `k` is when the request is answered, so each answer runs one turn. The exception is for every function and not for `k` alone, because a handler may hand the rest of a run on inside a function of its own, and nothing in that function tells it from another. So a run that a handler in the same function would have ended is held there too, until the function is applied. The effects layer has examples.

`Times` adds `a` up once for each `Succ` of a natural number: it descends on the second place and passes the first on. `SumTo` descends on its whole argument, an `Int` stepped down to 0.

```core-defs
Times = (a, n) |> { z |> 0, m |> IntAdd <| (a, Times <| (a, m)) } <| n
SumTo = n |> {
  (m, z) |> IntAdd <| (m, SumTo <| (IntSub <| (m, 1)))
  w |> 0
} <| (Greater <| (n, 0))
```

Where the number of times is a name the call stays, and it runs when the name is given. Where one `Succ` is known, one unfolding is made.

```core-runs
n |> Times <| (3, n)                  ⇒  n |> Times <| (3, n)
(n |> Times <| (3, n)) <| Two         ⇒  6
n |> Times <| (3, Succ <| n)          ⇒  n |> IntAdd <| (3, Times <| (3, n))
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

## Types as maps

A type is a core term. Each gives back what it accepts and fails otherwise. `Int`, `Unit`, `Less` and `IntAdd` are given maps; `First` and `Second` build the two cases of a sum. A comparison such as `Less` does not fail: it says whether it holds with a case, `First` or `Second`, around the pair it compared. `Holds` is the check made of it: it gives back the pair when the comparison holds, and has no arm for when it does not.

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

```core-runs
Nat <| Two                   ⇒  Two
Nat <| (Succ <| 7)           ⇒  fails
NatAdd <| (Two, Two)         ⇒  Succ <| (Succ <| Two)
```

A product of maps works part by part; a sum of maps is a block; an arrow wraps a function so that what goes in and what comes out are both checked; a type computed from a value is a function that gives a map.

```core-runs
Small <| 3                                                ⇒  3
Small <| 30                                               ⇒  fails
Small <| ()                                               ⇒  fails
PairOf <| (Int, Small) <| (7, 3)                          ⇒  (7, 3)
PairOf <| (Int, Small) <| (7, 30)                         ⇒  fails
EitherOf <| (Int, Unit) <| (Second <| ())                 ⇒  Second <| ()
Tuple <| Three <| (1, (2, (3, ())))                       ⇒  (1, (2, (3, ())))
Tuple <| Three <| (1, (2, ()))                            ⇒  fails
ArrowOf <| (Int, Small) <| (x |> IntAdd <| (x, 1)) <| 2   ⇒  3
ArrowOf <| (Int, Small) <| (x |> IntAdd <| (x, 1)) <| 20  ⇒  fails
```
