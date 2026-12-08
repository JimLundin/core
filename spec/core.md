# Core

The language is defined in layers, and this is the first, the core. The others are restated into it. Effects are named things in the core. The host answers the requests a program hands out. Elaboration fills in what a written program leaves out, and sugar is notation; both are rewritten into the layers before them. Only the core's equations are taken as given.

## Forms

```
x <| a          a name, filled
x |> f          a name, opened
( a, b )        side by side; () is nothing
{ a, b }        side by side, written with braces; {} is nothing
m <|> e         a meeting
x               what x is opened with
```

A name is a word. It is public, and an opened name meets the filled name of the same spelling, on either side, and nothing else.

## Reading

On the left of `<|` or `|>` there is always exactly one name, never an expression, and it is always that name, even where the name is bound. An arrow takes the one name on its left and everything on its right, up to a comma, a line break between items, or a closing bracket. So `m <|> x <| a <|> b` is `m <|> (x <| (a <|> b))`, and `x |> y |> f` is two opened names, one inside the other.

A meeting groups to the left. So `m <|> d <|> e` is `(m <|> d) <|> e`.

Brackets of either kind hold items separated by commas or by lines. Two or more items are side by side, grouped to the right, one item is that item, and no item is nothing. There is no other way to apply a map than to meet it.

## Scope

```
x |> f          inside f, x means what x is opened with
x <| a          inside a, x means what it meant just outside
```

A word used alone must be bound by an enclosing `|>` of that name. A word that nothing binds is refused, so `x <| x` with nothing around it is refused, and a tag with nothing in it is written `Red <| ()`.

So a filled name binds nothing, and nothing refers to itself.

## Laws

`a ≡ b` means the two sides are the same program, `y` is a name other than `x`, and `z` is any name, `x` or another.

```
(x |> f) <|> (x <| a)  ≡  f, with a for x
(x <| a) <|> (x |> f)  ≡  f, with a for x
(x |> f) <|> (y <| a)  ≡  ()
(y <| a) <|> (x |> f)  ≡  ()
(x |> f) <|> (z |> g)  ≡  ()
(x <| a) <|> (z <| b)  ≡  ()
```

```
{ m, n } <|> e         ≡  ( m <|> e, n <|> e )
(x |> f) <|> ( d, e )  ≡  ( (x |> f) <|> d, (x |> f) <|> e )
(x <| a) <|> ( d, e )  ≡  ( (x <| a) <|> d, (x <| a) <|> e )
() <|> e               ≡  ()
m <|> ()               ≡  ()
```

```
( a, () )        ≡  a
( a, b )         ≡  ( b, a )
( a, ( b, c ) )  ≡  ( ( a, b ), c )
( a )            ≡  a
{ a, {} }        ≡  a
{ a, b }         ≡  { b, a }
{ a, { b, c } }  ≡  { { a, b }, c }
{ a }            ≡  a
```

A comma on the left of a meeting is taken apart first. A comma on the right is taken apart only for an opened or a filled name on the left. A filled name is one name whatever it holds, so `x <| ( d, e )` is not taken apart.

So a meeting is the same in either order: where each side runs to opened names, filled names and commas, `m <|> e` and `e <|> m` run to the same result, up to the order and the grouping of the comma.

## Running

A term is run by using the laws from left to right wherever one applies, until none does. The laws of order and grouping are not used, and results are compared up to them. Whichever order the laws are used in, the result is the same. Two terms that are the same up to the laws of the comma run on to results that are the same up to them, however far each has been run. The body of an opened name is run before the name is filled, so everything that can be decided before the value arrives is decided. What a map meets is run before the map.

## Examples

`t ⇒ r` means `t` runs to what `r` runs to. Results are compared up to the order, the grouping and the units of the comma.

Each entry of a `core-defs` block is a filled name, `Name <| term`, and may refer to the entries before it, never to itself. Every later `core-runs` line is read as met from outside with each entry so far, `(Name |> line) <|> (Name <| term)`, so a bare `Name` there is what that entry holds.

```core-defs
Ada <| Ada <| ()
Bob <| Bob <| ()
Cy <| Cy <| ()
```

A filled name holds what it is given whole.

```core-runs
Ada                                    ⇒  Ada <| ()
Ada <| ()                              ⇒  Ada
Pair <| (first <| Ada, second <| Bob)  ⇒  Pair <| (second <| Bob, first <| Ada)
x <| (Ada, Bob)                        ⇒  x <| { Bob, Ada }
```

An opened name meets the filled name of its spelling, and inside it the name holds what was filled.

```core-runs
(x |> x) <|> (x <| Ada)                      ⇒  Ada
(x |> Pair <| first <| x) <|> (x <| Ada)     ⇒  Pair <| first <| Ada
(x |> y |> (x, y)) <|> (x <| Ada) <|> (y <| Bob)  ⇒  (Ada, Bob)
(f |> f <|> (x <| Ada)) <|> (f <| x |> x)    ⇒  Ada
(x |> x) <|> (x <| (Ada, Bob))               ⇒  (Bob, Ada)
(x |> x |> x) <|> (x <| Ada) <|> (x <| Bob)  ⇒  Bob
```

A filled name meets the opened name of its spelling in the same way.

```core-runs
(x <| Ada) <|> (x |> x)                                ⇒  Ada
(x <| Ada) <|> (x |> Pair <| first <| x)               ⇒  Pair <| first <| Ada
(y <| Bob) <|> ((x <| Ada) <|> (x |> y |> (x, y)))     ⇒  (Ada, Bob)
(f <| x |> x) <|> (f |> f <|> (x <| Ada))              ⇒  Ada
(f <| x |> x) <|> (f |> (x <| Ada) <|> f)              ⇒  Ada
{ x <| { Ada, Bob } } <|> { x |> x }                   ⇒  (Bob, Ada)
(x <| (y <| Bob, z <| Cy)) <|> (x |> x <|> (y |> y))   ⇒  Bob
```

Inside a filled name a word means what it meant just outside, so a name may be filled with what it is opened with.

```core-runs
( Succ |> ( Succ <| Succ ) ) <|> ( Succ <| ( a <| () ) )  ⇒  Succ <| ( a <| () )
( x |> ( y <| x ) ) <|> ( x <| Ada )                       ⇒  y <| Ada
a |> ( x |> ( y <| x ) ) <|> ( x <| a )                    ⇒  a |> y <| a
(x |> x <| x) <|> (x <| Ada)                               ⇒  x <| Ada
```

It misses another name in either order, a map met with a map gives nothing, and so does a filled name met with a filled name.

```core-runs
(x |> x) <|> (y <| Ada)             ⇒  ()
(y <| Ada) <|> (x |> x)             ⇒  ()
{ x |> x } <|> { y <| Ada }         ⇒  ()
{ y <| Ada } <|> { x |> x }         ⇒  ()
(x |> x) <|> (y |> y)               ⇒  ()
(x |> x) <|> (x |> x)               ⇒  ()
(x <| Ada) <|> (x <| Bob)           ⇒  ()
(x <| Ada) <|> (y <| Bob)           ⇒  ()
{ x <| Ada } <|> { y <| Bob }       ⇒  ()
(x <| Ada) <|> (x <| Bob, y <| Cy)  ⇒  ()
(x <| Bob, y <| Cy) <|> (x <| Ada)  ⇒  ()
```

Maps side by side each meet what they are met with, and a filled name met with maps side by side meets each of them. So they choose, in either order.

```core-runs
{ x |> x, y |> Seen <| () } <|> (x <| Ada)  ⇒  Ada
{ x |> x, y |> Seen <| () } <|> (y <| Ada)  ⇒  Seen <| ()
{ x |> x, y |> Seen <| () } <|> (z <| Ada)  ⇒  ()
( x |> x, y |> Seen <| () ) <|> (y <| Ada)  ⇒  Seen <| ()
(x <| Ada) <|> { x |> x, y |> Seen <| () }  ⇒  Ada
(y <| Ada) <|> { x |> x, y |> Seen <| () }  ⇒  Seen <| ()
(z <| Ada) <|> { x |> x, y |> Seen <| () }  ⇒  ()
(y <| Ada) <|> ( x |> x, y |> Seen <| () )  ⇒  Seen <| ()
```

An opened name met with things side by side meets each of them. So it projects, and maps side by side met with things side by side meet every one with every map. Things side by side met with an opened name or with maps do the same.

```core-runs
(x |> x) <|> (x <| Ada, y <| Bob)            ⇒  Ada
(y |> y) <|> { x <| Ada, y <| Bob }          ⇒  Bob
{ x |> x, y |> y } <|> (x <| Ada, y <| Bob)  ⇒  (Ada, Bob)
{ x |> Got <| x, y |> y } <|> (y <| Bob, x <| Ada)  ⇒  (Bob, Got <| Ada)
(x <| Ada, y <| Bob) <|> (x |> x)            ⇒  Ada
{ x <| Ada, y <| Bob } <|> (y |> y)          ⇒  Bob
(x <| Ada, y <| Bob) <|> { x |> x, y |> y }  ⇒  (Ada, Bob)
(y <| Bob, x <| Ada) <|> { x |> Got <| x, y |> y }  ⇒  (Bob, Got <| Ada)
```

Opened and filled names may stand side by side on both sides, and the meeting is the same in either order.

```core-runs
{ x |> x, y <| Bob } <|> (x <| Ada, y |> y)  ⇒  (Ada, Bob)
(x <| Ada, y |> y) <|> { x |> x, y <| Bob }  ⇒  (Ada, Bob)
{ x |> x, x <| Bob } <|> { x <| Ada, x |> Got <| x }  ⇒  (Ada, Got <| Bob)
{ x <| Ada, x |> Got <| x } <|> { x |> x, x <| Bob }  ⇒  (Ada, Got <| Bob)
```

Nothing meets nothing, and is met with nothing.

```core-runs
() <|> (x <| Ada)          ⇒  ()
{} <|> (x <| Ada)          ⇒  ()
(x |> x) <|> ()            ⇒  ()
{ x |> x, y |> y } <|> {}  ⇒  ()
(x <| Ada) <|> ()          ⇒  ()
() <|> (x |> x)            ⇒  ()
{} <|> { x <| Ada, y <| Bob }  ⇒  ()
(x <| Ada, y <| Bob) <|> {}    ⇒  ()
```

Nothing beside a term is that term, and the order and the grouping of things side by side do not matter.

```core-runs
(Ada, ())             ⇒  Ada
((), Ada)             ⇒  Ada
{ Ada, {} }           ⇒  Ada
{ {}, Ada }           ⇒  Ada
(Ada, Bob)            ⇒  (Bob, Ada)
{ Ada, Bob }          ⇒  { Bob, Ada }
(Ada, (Bob, Cy))      ⇒  ((Ada, Bob), Cy)
{ Ada, { Bob, Cy } }  ⇒  { { Ada, Bob }, Cy }
{ Ada, Bob, Cy }      ⇒  (Cy, (Bob, Ada))
( Ada )               ⇒  Ada
{ Ada }               ⇒  Ada
```

## Recursion

Nothing refers to itself. A map goes on with itself by being met with itself: it is opened on `self`, and where it goes on it meets `self` filled with `self`. A number is `Zero <| ()`, or `Succ` holding a number, and `D` counts one down.

```core-defs
D <| self |> { Zero |> Zero <| (), Succ |> (self <|> (self <| self)) <|> Succ }
```

```core-runs
D <|> (self <| D) <|> (Succ <| Zero <| ())  ⇒  Zero <| ()
D <|> (self <| D) <|> (Succ <| Succ <| Zero <| ())  ⇒  Zero <| ()
```

`Again` does this once for every map. It takes the map as `step`, and hands `step`, as `self`, what `Again` gives.

```core-defs
Again <| step |> (self |> step <|> (self <| self <|> (self <| self))) <|> (
  self <| self |> step <|> (self <| self <|> (self <| self))
)
```

```
Again <|> (step <| f)  ≡  f <|> (self <| Again <|> (step <| f))
```

Both sides run to the same term. So the map is written as it reads, with `self` where it goes on.

```core-defs
Down <| Again <|> (step <| self |> { Zero |> Zero <| (), Succ |> self <|> Succ })
```

`Again` met with the map is a map met with itself under `self`. Met with a number, it gives the map met with `self <| Down`, so the map chooses with `Down` for `self`, and the arm for `Succ` meets `Down` again. Each line runs to what the next runs to.

```core-runs
Down <|> (Succ <| Zero <| ())  ⇒
  (self |> { Zero |> Zero <| (), Succ |> self <|> Succ }) <|> (self <| Down) <|>
    (Succ <| Zero <| ())
(self |> { Zero |> Zero <| (), Succ |> self <|> Succ }) <|> (self <| Down) <|>
  (Succ <| Zero <| ())  ⇒  { Zero |> Zero <| (), Succ |> Down <|> Succ } <|> (Succ <| Zero <| ())
{ Zero |> Zero <| (), Succ |> Down <|> Succ } <|> (Succ <| Zero <| ())  ⇒  Down <|> (Zero <| ())
Down <|> (Zero <| ())  ⇒  Zero <| ()
```

A map met with itself is `(x |> f) <|> (x <| x |> f)`, the same opened name on both sides. It is left as it is until it is met. Outside every opened name it is unfolded whenever it is met, on either side. Inside an opened name it is unfolded only where it can choose at once: what it unfolds to is two or more opened names side by side, or an opened name whose body is, met with something; and what it is met with is a finished filled name or finished filled names side by side. Anywhere else inside an opened name it is left as it is written, and runs when the name is filled.

```core-defs
Two <| Succ <| Succ <| Zero <| ()
Double <| Again <|> (step <| self |> {
  Zero |> Zero <| ()
  Succ |> Succ <| Succ <| self <|> Succ
})
```

Inside the arm for `Succ`, `Succ` is the number it holds, and inside `Succ <| ...` it still is.

```core-runs
Double <|> (Zero <| ())  ⇒  Zero <| ()
Double <|> Two           ⇒  Succ <| Succ <| Two
Double <|> Ada           ⇒  ()
(Succ <| Zero <| ()) <|> Down  ⇒  Zero <| ()
```

A map met with itself may give what has no end. It is unfolded only as far as it is met.

```core-defs
Ones <| Again <|> (step <| self |> (Head <| One <| (), Tail <| self))
```

```core-runs
(Head |> Head) <|> Ones                       ⇒  One <| ()
(Head |> Head) <|> ((Tail |> Tail) <|> Ones)  ⇒  One <| ()
(Head |> Head) <|> ((Tail |> Tail) <|> ((Tail |> Tail) <|> Ones))  ⇒  One <| ()
(Tail |> Tail) <|> Ones                       ⇒  Ones
```

Inside an opened name a map met with itself is unfolded only where it chooses at once.

```core-runs
n |> Double <|> n                          ⇒  n |> Double <|> n
n |> Double <|> (Succ <| n)                ⇒  n |> Succ <| Succ <| Double <|> n
(n |> Double <|> (Succ <| n)) <|> (n <| Zero <| ())  ⇒  Two
n |> Double                                ⇒  n |> Double
n |> Ones                                  ⇒  n |> Ones
n |> (Head |> Head) <|> Ones               ⇒  n |> (Head |> Head) <|> Ones
(n |> (Head |> Head) <|> Ones) <|> (n <| ())  ⇒  One <| ()
n |> (x |> x) <|> n                        ⇒  n |> (x |> x) <|> n
(n |> (x |> x) <|> n) <|> (n <| x <| Ada)  ⇒  Ada
```
