# Core

The language is defined in layers, and this is the first: the core. The others are restated into it. Effects are definitions in the core. The host answers the requests a program hands out. Elaboration fills in what a written program leaves out, and sugar is notation; both are rewritten into the layers before them. Only the core's equations are taken as given.

Six elements write all of the core: a name, `|>`, `<|`, `( , )`, `{ , }` and `=`. Each is introduced below with the equation that says what it is in terms of those before it. `a ≡ b` means the two sides are the same program. `t ⇒ r` is an example: `t` runs to what `r` runs to.

## A name and the two arrows

A name stands for a value. `x |> body` is a function: `body` with a slot left open, and `x` is the name of the slot. `f <| v` is application: it fills the slot of `f` with `v`. The two arrows are each other's opposite, one opens and one fills, and a term does not say what its slots hold.

```
S   (x |> body) <| v    ≡  body, with v for x
E   x |> f <| x         ≡  f
```

S is all a function does. E says a function is nothing more than what it does when applied.

```core-runs
(x |> x) <| 7                 ⇒  7
(f |> f <| 7) <| (x |> x)     ⇒  7
x |> (y |> y) <| x            ⇒  y |> y
```

## A product

`(u, v)` is a product: several values held together. `()` is the product of none. A product has no items or several, never one.

A function takes one value. To take several it takes a product and names the parts: in `(a, b) |> body` the slot holds a product, and `a` and `b` are its parts. So brackets build a product and the names of a function take it apart.

```
S   ((a, b) |> body) <| (u, v)    ≡  body, with u for a and v for b
```

```core-runs
((a, b) |> (b, a)) <| (1, 2)      ⇒  (2, 1)
((a, b) |> a) <| (1, (2, 3))      ⇒  1
((a, b) |> a) <| 1                ⇒  fails
```

## A sum

A product holds all of its parts; a value of a sum is one of its cases. `First <| v` is the first case holding `v`, and `Second <| v` the second. A sum's cases are told apart by their order, and a case with a name is a definition of it by its place.

`{ f, g }` is a block: a function of a sum, with a function for each case in the sum's order. Applying it chooses. So a case builds a value of a sum and a block takes it apart, as brackets and names do for a product.

```
B   { f, g } <| (First <| u)     ≡  f <| u
    { f, g } <| (Second <| u)    ≡  g <| u
```

`{}` is the block with no case. No value is in the empty sum, so it accepts nothing.

```core-runs
{ a |> (a, a), b |> () } <| (First <| 3)     ⇒  (3, 3)
{ a |> (a, a), b |> () } <| (Second <| 3)    ⇒  ()
{ a |> a, b |> b } <| 3                      ⇒  fails
{} <| (First <| 3)                           ⇒  fails
```

## A definition

`x = v |> body` names `v` as `x` in `body`. It is the two arrows meeting: a slot opened and filled on the spot.

```
    x = v |> body    ≡  (x |> body) <| v        when v does not use x
```

But `=` is more than the meeting. In `(x |> body) <| v` the name is visible in `body` only; in `x = v |> body` it is visible in `v` as well, and there it stands for `v`. That is how a value refers to itself, and the arrows alone cannot write it.

```
D   x = v |> body    ≡  body, with v for x; inside v, x still stands for v
```

Other languages mark this with a word such as `rec`; here it is what `=` means. A block that names itself walks a value of a sum that holds itself:

```core-defs
Zero  = First <| ()
Succ  = n |> Second <| n
Two   = Succ <| (Succ <| Zero)
Three = Succ <| Two
NatAdd = (a, b) |> { z |> b, n |> Succ <| (NatAdd <| (n, b)) } <| a
```

```core-runs
NatAdd <| (Two, Two)         ⇒  Succ <| (Succ <| Two)
```

A definition that uses its own name need not come to an end, and nothing in the core says that it does.

## Failing

An application outside what a function accepts fails: a function of a product given something else, a block given something that is not a case, `{}` given anything. A term one of whose parts fails fails. Failing is the one outcome a term has other than a value.

## Integers

The integer is the only data the core is given; everything else is built from it with products and sums. An integer is written `42` or `-3`, and has no bound: no arithmetic overflows.

Arithmetic and comparison are given as functions of a product of two integers, and fail on anything else. Arithmetic gives an integer. A comparison does not fail when it does not hold: it gives back the pair it was given, as the first case when it holds and as the second when it does not, so a block chooses on it.

```core-runs
IntAdd <| (40, 2)                      ⇒  42
IntSub <| (7, 10)                      ⇒  -3
IntMul <| (99999999999, 99999999999)   ⇒  9999999999800000000001
IntDiv <| (-7, 2)                      ⇒  -4
IntMod <| (-7, 2)                      ⇒  1
IntDiv <| (7, 0)                       ⇒  fails
Less <| (1, 2)                         ⇒  First <| (1, 2)
Less <| (2, 1)                         ⇒  Second <| (2, 1)
Equal <| ((), 4)                       ⇒  fails
{ (a, b) |> a, (a, b) |> b } <| (Greater <| (5, 3))    ⇒  5
```

## A check

A check is a function that gives back what it accepts and fails on anything else. `Int` and `Unit` are given: `Int` gives back an integer, and `Unit` gives back `()`. Every other check is written with the elements above, and this is all a type is: a function applied to a value.

```core-runs
Int <| 7       ⇒  7
Int <| ()      ⇒  fails
Unit <| ()     ⇒  ()
```

A comparison becomes a check with a block that has no arm for the case where it does not hold. A check of a product checks each part; a check of a sum is a block; a check of a function wraps it so that what goes in and what comes out are both checked; a check that depends on a value is a function that gives a check; and a check of a sum that holds itself names itself.

```core-defs
Holds    = { v |> v, {} }
Small    = n |> ((a, b) |> a) <| (Holds <| (Less <| (Int <| n, 10)))
PairOf   = (A, B) |> ((a, b) |> (A <| a, B <| b))
EitherOf = (A, B) |> { a |> First <| (A <| a), b |> Second <| (B <| b) }
ArrowOf  = (A, B) |> (f |> (x |> B <| (f <| (A <| x))))
Nat      = { z |> First <| (Unit <| z), n |> Second <| (Nat <| n) }
Tuple    = { z |> Unit, n |> PairOf <| (Int, Tuple <| n) }
```

```core-runs
Small <| 3                                                ⇒  3
Small <| 30                                               ⇒  fails
PairOf <| (Int, Small) <| (7, 3)                          ⇒  (7, 3)
PairOf <| (Int, Small) <| (7, 30)                         ⇒  fails
EitherOf <| (Int, Unit) <| (Second <| ())                 ⇒  Second <| ()
ArrowOf <| (Int, Small) <| (x |> IntAdd <| (x, 1)) <| 2   ⇒  3
ArrowOf <| (Int, Small) <| (x |> IntAdd <| (x, 1)) <| 20  ⇒  fails
Nat <| Two                                                ⇒  Two
Nat <| (Succ <| 7)                                        ⇒  fails
Tuple <| Three <| (1, (2, (3, ())))                       ⇒  (1, (2, (3, ())))
Tuple <| Three <| (1, (2, ()))                            ⇒  fails
```

## Running

A term is run by using the equations from left to right wherever one applies, until none does. Running does not wait for a function to be applied: the body of a function is run with its slot still open, so everything that can be decided before the value arrives is decided, and what cannot be is left as it is written. What is left is a program again, and it is run again when the value is given. Whichever order the equations are used in, the result is the same.

```core-runs
x |> IntAdd <| (x, IntMul <| (6, 7))         ⇒  x |> IntAdd <| (x, 42)
(x |> IntAdd <| (x, IntMul <| (6, 7))) <| 1  ⇒  43
x |> (Small <| 3, x)                         ⇒  x |> (3, x)
(x |> (Small <| 30, x)) <| 1                 ⇒  fails
```

There is no checker beside this. A check that can be decided before the program is given its input is decided then: it gives its value back and is gone, or it fails, and the failure stands in what is left before the program is given anything.

**What is known of a name.** Running uses what is known at the time, and what is known of a name is the checks that have been applied to what it is bound to.

```
K   T <| x    ≡  x      when x is known to have passed the check T
```

The checks known in this way are the given ones, `Int` and `Unit`.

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

**A definition that uses its own name.** Inside a function whose slot is still open, such a definition is used only where it can choose at once: where it is a block, or a function that applies a block to its argument or to a part of it, and what it would choose on is already a case. Anywhere else inside the function the use is left as it is written, and runs when the function is applied. Outside every function it is always used.

```core-defs
Times = (a, n) |> { z |> 0, m |> IntAdd <| (a, Times <| (a, m)) } <| n
SumTo = n |> {
  (m, z) |> IntAdd <| (m, SumTo <| (IntSub <| (m, 1)))
  w |> 0
} <| (Greater <| (n, 0))
```

```core-runs
Times <| (3, Two)                     ⇒  6
SumTo <| 4                            ⇒  10
n |> Times <| (3, n)                  ⇒  n |> Times <| (3, n)
(n |> Times <| (3, n)) <| Two         ⇒  6
n |> Times <| (3, Succ <| n)          ⇒  n |> IntAdd <| (3, Times <| (3, n))
n |> SumTo <| n                       ⇒  n |> SumTo <| n
```
