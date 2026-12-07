# Core

The language is defined in layers, and this is the first: the core. The others are restated into it. Effects are definitions in the core. The host answers the requests a program hands out. Elaboration fills in what a written program leaves out, and sugar is notation; both are rewritten into the layers before them. Only the core's equations are taken as given.

Five forms write all of the core: a name, a map given by a rule `x |> body`, a map given by its entries `{ x = u, y = v }`, application `f <| v` and a definition `x = v |> body`. Each is introduced below with the equation that says what it is in terms of those before it. `a ≡ b` means the two sides are the same program. `t ⇒ r` is an example: `t` runs to what `r` runs to.

## A name and a rule

A name stands for a value. `x |> body` is a map given by a rule: `body` with a slot left open, and `x` is the name of the slot. `f <| v` is application: it fills the slot of `f` with `v`. The two arrows are each other's opposite, one opens and one fills, and a term does not say what its slots hold.

```
S   (x |> body) <| v    ≡  body, with v for x
```

S is all a rule does.

```core-runs
(x |> x) <| (y |> y)                      ⇒  y |> y
(f |> f <| (y |> y)) <| (x |> x)          ⇒  y |> y
(f |> g |> f) <| (x |> x) <| (y |> y)     ⇒  x |> x
```

## Entries and an index

`{ x = u, y = v }` is a map given by its entries: each entry is a label and a value, and applied to a label the map gives the value of that entry. `{}` is the map with no entry. A label is written once in a map, and the order the entries are written in does not matter.

A name that nothing binds, neither an enclosing `|>` nor an `=`, stands for itself: it is an index. An index is what a label is when it is given to a map. Nothing else is given: a value of the core is a map, an index, or a case built from them as below.

```
B   { x = u, y = v } <| x    ≡  u
    { x = u, y = v } <| z    ≡  {}        for any other index z
    {} <| v                  ≡  {}
```

A map given by its entries looks up an index, and a map is not an index: applied to a map, whether given by a rule or by its entries, it gives `{}`. `{}` gives `{}` whatever it is applied to.

```core-runs
{ name = Ada, born = Early } <| name      ⇒  Ada
{ born = Early, name = Ada } <| name      ⇒  Ada
{ name = Ada, born = Early } <| height    ⇒  {}
{} <| name                                ⇒  {}
{ name = Ada } <| { name = Ada }          ⇒  {}
{ name = Ada } <| (x |> name)             ⇒  {}
```

A tuple is a map from names. A map that swaps the two items of a pair gives a new map whose entries look up the old one:

```core-defs
Swap = pair |> { first = pair <| second, second = pair <| first }
```

```core-runs
Swap <| { first = Left, second = Right }              ⇒  { first = Right, second = Left }
Swap <| (Swap <| { first = Left, second = Right })    ⇒  { second = Right, first = Left }
```

A map is nothing more than what it gives when it is applied:

```
E   x |> f <| x    ≡  f        when f is a map, not an index
```

An index is not a map. `x |> Left <| x` is a map given by a rule, and it is not `Left`: an index is told apart from a map when it is looked up.

```core-runs
x |> (y |> y) <| x                        ⇒  y |> y
(x |> { first = Left } <| x) <| first     ⇒  Left
{ Left = Found } <| Left                  ⇒  Found
{ Left = Found } <| (x |> Left <| x)      ⇒  {}
```

## A case and choosing

An index applied to a value is a case: the index beside what it holds. `Some <| x` is the case `Some` holding `x`, and `(Pair <| a) <| b` holds two. No equation is used on a case itself: it is data, and only what it holds is run. A map given by its entries chooses on a case by its index:

```
C   { ... } <| (k <| a)    ≡  ({ ... } <| k) <| a        when k <| a is a case
```

C is used on a map given by its entries, never on a map given by a rule: a rule is given the case whole, by S. So a case builds a value and a map by entries takes it apart, with an entry for each index it can hold.

```core-runs
{ Some = x |> x, None = x |> Nothing } <| (Some <| Found)     ⇒  Found
{ Some = x |> x, None = x |> Nothing } <| (None <| {})        ⇒  Nothing
{ Pair = a |> b |> b } <| (Pair <| Left <| Right)             ⇒  Right
{ Some = x |> x } <| (None <| Found)                          ⇒  {}
(x |> x) <| (Some <| Found)                                   ⇒  Some <| Found
```

A number is `Zero`, or `Succ` holding a number. A list is a map from a number: the entry for `Zero` is its first item, and the entry for `Succ` is the list of the items after it. C looks a number up one `Succ` at a time.

```core-defs
Two     = Succ <| (Succ <| Zero)
Three   = Succ <| Two
Letters = { Zero = A, Succ = { Zero = B, Succ = { Zero = C } } }
```

```core-runs
Letters <| Zero                          ⇒  A
Letters <| (Succ <| Zero)                ⇒  B
Letters <| Two                           ⇒  C
Letters <| Three                         ⇒  {}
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

Other languages mark this with a word such as `rec`; here it is what `=` means. A map that names itself walks a number:

```core-defs
Add = a |> b |> { Zero = b, Succ = n |> Succ <| (Add <| n <| b) } <| a
```

```core-runs
x = { here = There } |> x <| here                              ⇒  There
count = { Zero = Done, Succ = n |> count <| n } |> count <| Three  ⇒  Done
Add <| Two <| Two                                              ⇒  Succ <| (Succ <| Two)
Letters <| (Add <| Two <| Zero)                                ⇒  C
```

A definition that uses its own name need not come to an end, and nothing in the core says that it does.

## Running

A term is run by using the equations from left to right wherever one applies, until none does. Running does not wait for a rule to be applied: the body of a rule is run with its slot still open, so everything that can be decided before the value arrives is decided, and what cannot be is left as it is written. What is left is a program again, and it is run again when the value is given. Whichever order the equations are used in, the result is the same.

An argument is run before the map it is given to. A map given by its entries waits when it is given a name bound by a rule, or something still running: it is used once what it is given is an index, a case or a map.

```core-runs
x |> { first = x, second = Left } <| first        ⇒  x |> x
x |> { Some = y |> y } <| (Some <| x)             ⇒  x |> x
x |> { Some = y |> y } <| x                       ⇒  x |> { Some = y |> y } <| x
(x |> { Some = y |> y } <| x) <| (Some <| Found)  ⇒  Found
```

**A definition that uses its own name.** Inside a rule whose slot is still open, such a definition is used only where it can choose at once: where its value is a map given by its entries, or a rule whose body is a map given by its entries applied to the name of its slot, and what it is applied to is a case or an index. Anywhere else inside the rule the use is left as it is written, and runs when the rule is applied. Outside every rule it is always used.

```core-defs
Double = n |> { Zero = Zero, Succ = m |> Succ <| (Succ <| (Double <| m)) } <| n
```

```core-runs
Double <| Two                       ⇒  Succ <| (Succ <| (Succ <| (Succ <| Zero)))
n |> Double <| n                    ⇒  n |> Double <| n
n |> Double <| (Succ <| n)          ⇒  n |> Succ <| (Succ <| (Double <| n))
(n |> Double <| (Succ <| n)) <| Zero  ⇒  Two
n |> Double                         ⇒  n |> Double
n |> Add <| Two <| n                ⇒  n |> Add <| Two <| n
(n |> Add <| Two <| n) <| Two       ⇒  Add <| Two <| Two
```
