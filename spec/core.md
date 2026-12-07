# Core

The language is defined in layers, and this is the first, the core. The others are restated into it. Effects are definitions in the core. The host answers the requests a program hands out. Elaboration fills in what a written program leaves out, and sugar is notation; both are rewritten into the layers before them. Only the core's equations are taken as given.

## Forms

```
x <| a          a name, filled with a
x |> f          a name, opened; inside f, x stands for what it is filled with
( a, b )        the comma, a and b side by side
()              nothing
{ a, b }        the same comma, written with braces; {} is ()
m <| e          application, a map meets what it is given
x = a |> f      a definition
```

A name is public. An opened name meets the filled name of the same spelling, and nothing else.

A name written with no binder around it is a filled name, and `x` alone is `x <| ()`. Inside `x |> f`, `x` is the name that is opened, and there `x <| a` applies what `x` stands for to `a`.

Brackets of either kind hold items separated by commas or by lines. Two or more items are the comma, grouped to the right, one item is that item, and no item is `()`. `x |> y |> f` is two opened names, one inside the other.

## Laws

`a ≡ b` means the two sides are the same program.

```
(x |> f) <| (x <| a)        ≡  f, with a for x
(x |> f) <| (y <| a)        ≡  ()                    when y is another name
(x |> f) <| (y |> g)        ≡  ()
{ m, n } <| e               ≡  ( m <| e, n <| e )
(x |> f) <| ( d, e )        ≡  ( (x |> f) <| d, (x |> f) <| e )
() <| e                     ≡  ()
(x |> f) <| ()              ≡  ()
( a, () )                   ≡  a
( (), a )                   ≡  a
( a, b )                    ≡  ( b, a )
( a, ( b, c ) )             ≡  ( ( a, b ), c )
( a )                       ≡  a
{ a }                       ≡  a
x = a |> f                  ≡  f, with a for x; inside a, x still stands for a
```

A comma on the left is taken apart first. A comma on the right is taken apart only for an opened name on the left. A filled name is one name whatever it holds, so `x <| ( d, e )` is not taken apart.

When `a` does not use `x`, `x = a |> f` is `(x |> f) <| (x <| a)`.

## Examples

`t ⇒ r` means `t` runs to what `r` runs to. Results are compared up to the order, the grouping and the units of the comma.

A name alone is a name filled with nothing, and a filled name holds what it is given whole.

```core-runs
Ada                                         ⇒  Ada <| ()
Pair <| (first <| Ada, second <| Bob)       ⇒  Pair <| (second <| Bob, first <| Ada)
x <| (Ada, Bob)                             ⇒  x <| (Bob, Ada)
```

An opened name meets the filled name of its spelling.

```core-runs
(x |> x) <| (x <| Ada)                      ⇒  Ada
(x |> Pair <| (first <| x)) <| (x <| Ada)   ⇒  Pair <| (first <| Ada)
(x |> y |> (x, y)) <| (x <| Ada) <| (y <| Bob)  ⇒  (Ada, Bob)
(f |> f <| (x <| Ada)) <| (f <| (x |> x))   ⇒  Ada
(x |> x) <| (x <| (Ada, Bob))               ⇒  (Bob, Ada)
```

It misses another name, and a map given a map gives nothing.

```core-runs
(x |> x) <| (y <| Ada)                      ⇒  ()
(x |> x) <| (y |> y)                        ⇒  ()
(x |> x) <| (x |> x)                        ⇒  ()
```

A comma of maps meets what it is given with each of them. So it chooses.

```core-runs
{ x |> x, y |> Seen } <| (x <| Ada)         ⇒  Ada
{ x |> x, y |> Seen } <| (y <| Ada)         ⇒  Seen
{ x |> x, y |> Seen } <| (z <| Ada)         ⇒  ()
```

An opened name given a comma meets each item. So it projects, and a comma of maps given a comma meets every item with every map.

```core-runs
(x |> x) <| (x <| Ada, y <| Bob)            ⇒  Ada
(y |> y) <| (x <| Ada, y <| Bob)            ⇒  Bob
{ x |> x, y |> y } <| (x <| Ada, y <| Bob)  ⇒  (Ada, Bob)
{ x |> Got <| x, y |> y } <| (y <| Bob, x <| Ada)  ⇒  (Bob, Got <| Ada)
```

Nothing gives nothing, and is given nothing.

```core-runs
() <| (x <| Ada)                            ⇒  ()
{} <| (x <| Ada)                            ⇒  ()
(x |> x) <| ()                              ⇒  ()
```

Nothing beside a term is that term, and the order and the grouping of a comma do not matter.

```core-runs
(Ada, ())                                   ⇒  Ada
((), Ada)                                   ⇒  Ada
{ Ada, {} }                                 ⇒  Ada
(Ada, Bob)                                  ⇒  (Bob, Ada)
(Ada, (Bob, Cy))                            ⇒  ((Ada, Bob), Cy)
{ Ada, Bob, Cy }                            ⇒  (Cy, (Bob, Ada))
( Ada )                                     ⇒  Ada
{ Ada }                                     ⇒  Ada
```

A definition names a value in what follows it.

```core-runs
x = Ada |> Pair <| (first <| x)             ⇒  Pair <| (first <| Ada)
x = (y |> y) |> x <| (y <| Ada)             ⇒  Ada
```

Inside its value, the name of a definition stands for the value itself. That is how a value refers to itself. A number is `Zero`, or `Succ` holding a number.

```core-runs
count = { Zero |> Done, Succ |> count <| Succ } |> count <| (Succ <| (Succ <| Zero))  ⇒  Done
```

```core-defs
Two    = Succ <| (Succ <| Zero)
Nought = Zero
Next   = number |> Succ <| number
Double = {
  Zero |> Nought
  Succ |> Next <| (number <| (Next <| (number <| (Double <| Succ))))
}
```

Inside the arm for `Succ`, `Succ` stands for the number it holds, so the arm builds with `Next` and `Nought`.

```core-runs
Double <| Zero                              ⇒  Zero
Double <| Two                               ⇒  Succ <| (Succ <| Two)
Double <| Ada                               ⇒  ()
```

## Running

A term is run by using the laws from left to right wherever one applies, until none does; the laws of order and grouping are not used, and results are compared up to them. Whichever order the laws are used in, the result is the same. The body of an opened name is run before the name is filled, so everything that can be decided before the value arrives is decided. An argument is run before the map it is given to.

A definition that uses its own name is always unfolded outside every opened name. Inside one, it is unfolded only where it can choose at once, where its value is an opened name or a comma of opened names, and what it is given is a filled name or a comma of filled names. Anywhere else inside an opened name it is left as it is written, and runs when the name is filled.

```core-runs
n |> Double <| n                            ⇒  n |> Double <| n
n |> Double <| (Succ <| n)                  ⇒
  n |> Next <| (number <| (Next <| (number <| (Double <| n))))
(n |> Double <| (Succ <| n)) <| (n <| Zero) ⇒  Two
n |> Double                                 ⇒  n |> Double
n |> (x |> x) <| n                          ⇒  n |> (x |> x) <| n
(n |> (x |> x) <| n) <| (n <| (x <| Ada))   ⇒  Ada
```
