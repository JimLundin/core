# Core

The language is defined in layers, and this is the first, the core. The others are restated into it. Effects are named things in the core. The host answers the requests a program hands out. Elaboration fills in what a written program leaves out, and sugar is notation; both are rewritten into the layers before them. Only the core's equations are taken as given.

## Forms

```
{ a, b }        a sum; {} is the sum of nothing
( a, b )        a product; () is the product of nothing
x |> f          a name, opened without a private word
x <| a          a name, closed without a private word
x = b |> f      a name, opened
x = w <| a      a name, closed
f <| b = x      a name, opened, written the other way round
a |> w = x      a name, closed, written the other way round
m <|> e         a meeting
b               what the word b stands for
```

A name is a word, and so is what stands on the other side of `=`. The name is public: an opened name meets the closed name of the same spelling, and nothing else. The other word is private: it is only what the name is called on the far side of the arrow.

## Reading

An arrow may have a single public name on its left. It takes the same right side as a pair on the left. A mirrored arrow is written with its pair. Otherwise an arrow has a pair on one side of it, a name and a word joined by `=`, with the word next to the arrow and the name away from it. On the other side is a term.

A pair on the left takes everything on the right of its arrow, up to a comma, a line break between items, or a closing bracket. So `x = b |> y = c |> ( b, c )` is `x = b |> ( y = c |> ( b, c ) )`.

A pair on the right takes one word or one bracket on the left of its arrow. So `m <|> a |> w = x` is `m <|> ( a |> w = x )`, and what is longer than a word is put in a bracket.

A meeting groups to the left. So `m <|> d <|> e` is `( m <|> d ) <|> e`.

A bracket of either kind holds items separated by commas or by lines. Two or more items in braces are a sum and in parentheses a product, grouped to the right, and one item is that item.

## Scope

```
x = b |> f      inside f, b means what x is met with
x = w <| a      inside a, w means this closed name
```

A word used alone must be bound by a pair whose arrow reaches it, the nearest one of that word. A word that nothing binds is refused. A bare arrow introduces no word. Its body keeps the surrounding scope. A tag with nothing in it may be written `Red <| ()`.

A word may be changed for another everywhere its pair reaches, so long as no word comes to mean something else. Two terms that differ only so are the same term.

## Laws

`a ≡ b` means the two sides are the same program. `x`, `y` and `z` are names, `y` other than `x`, and `z` any name. The words of a law are all different, and a word a law brings in is used nowhere else. `p` is an opened name, a closed name, `()`, or such things in a product.

```
{ a, {} }        ≡  a
{ a, b }         ≡  { b, a }
{ a, { b, c } }  ≡  { { a, b }, c }
( a, () )        ≡  a
( a, b )         ≡  ( b, a )
( a, ( b, c ) )  ≡  ( ( a, b ), c )
( a, {} )        ≡  {}
( a, { b, c } )  ≡  { ( a, b ), ( a, c ) }
```

```
f <| b = x  ≡  x = b |> f
a |> w = x  ≡  x = w <| a
```

```
m <|> e         ≡  e <|> m
{ m, n } <|> e  ≡  { m <|> e, n <|> e }
{} <|> e        ≡  {}
( m, n ) <|> p  ≡  ( m <|> p, n <|> p )
() <|> p        ≡  ()
```

```
( x = b |> f ) <|> ( y = w <| a )  ≡  ()
( x = b |> f ) <|> ( z = c |> g )  ≡  ()
( x = w <| a ) <|> ( z = v <| d )  ≡  ()
```

```
( x = b |> b ) <|> ( x = w <| a )  ≡  ( x = w |> a ) <|> ( x = v <| ( x = w <| a ) )
( x = b |> c ) <|> ( x = w <| a )  ≡  c
( x = b |> {} ) <|> ( x = w <| a )  ≡  {}
( x = b |> () ) <|> ( x = w <| a )  ≡  ()
( x = b |> { f, g } ) <|> ( x = w <| a )
  ≡  { ( x = b |> f ) <|> ( x = w <| a ), ( x = b |> g ) <|> ( x = w <| a ) }
( x = b |> ( f, g ) ) <|> ( x = w <| a )
  ≡  ( ( x = b |> f ) <|> ( x = w <| a ), ( x = b |> g ) <|> ( x = w <| a ) )
( x = b |> m <|> e ) <|> ( x = w <| a )
  ≡  ( ( x = b |> m ) <|> ( x = w <| a ) ) <|> ( ( x = b |> e ) <|> ( x = w <| a ) )
( x = b |> z = c |> g ) <|> ( x = w <| a )  ≡  z = c |> ( x = b |> g ) <|> ( x = w <| a )
( x = b |> z = c <| g ) <|> ( x = w <| a )  ≡  z = c <| ( x = b |> g ) <|> ( x = w <| a )
```

On a matching meeting a bare open gives its body. A bare close supplies its content whole. The word of a close that names itself stands for the whole close.

```
( x |> f ) <|> ( x = w <| a )      ≡  f
( x |> f ) <|> ( x <| a )          ≡  f
( x = b |> b ) <|> ( x <| a )      ≡  a
( x = b |> b ) <|> ( x = w <| w )  ≡  x = w <| w
```

A sum and a product are each the same in any order and any grouping, a product spreads over a sum, and a product with `{}` in it is `{}`.

A meeting is the same in either order. It spreads over a sum on either side, whatever the other side is. It spreads over a product only where the other side is `p`, for that side is then written twice, and a sum written twice would choose twice. So a sum is taken apart first.

An opened name met with the closed name of its spelling is carried into its body one form at a time by the laws for its body. Where it reaches its own word it leaves what the closed name holds, in which the closed name's word stands for the closed name. Where it reaches any other word it leaves that word. Neither arrow is taken apart otherwise: a closed name holds what it is given whole, and so does an opened name.

## Running

A term is run by using the laws from left to right wherever one applies, until none does. The laws of order and grouping and the two laws of writing an arrow the other way round are not used, and results are compared up to them.

What a meeting holds is run before the meeting is. The body of an opened name is run before the name is met, so everything that can be decided before the value arrives is decided. Inside the body of an opened name, a closed name that uses its own word is not met: the meeting is left as it is written, and runs when the opened name around it is met.

## Examples

`t ⇒ r` means `t` runs to what `r` runs to. Results are compared up to the order and the grouping of a sum, of a product and of a meeting.

Each entry of a `core-defs` block is a closed name, `Name <| term` or `Name = word <| term`, and may refer to the entries before it, and by its word to itself. Every later `core-runs` line is read as met from outside with each entry so far, `( Name = Name |> line ) <|> ( Name = word <| term )`, so a bare `Name` there is what that entry holds.

```core-defs
Ada = v <| Ada = v <| ()
Bob = v <| Bob = v <| ()
Cy = v <| Cy = v <| ()
```

An opened name meets the closed name of its spelling, in either order, and inside it the word stands for what the closed name holds.

```core-runs
( x = b |> b ) <|> ( x = w <| Ada )                 ⇒  Ada
( x = w <| Ada ) <|> ( x = b |> b )                 ⇒  Ada
( x = b |> Pair = p <| b ) <|> ( x = w <| Ada )     ⇒  Pair = p <| Ada
( x = b |> Pair = p <| ( b, b ) ) <|> ( x = w <| Ada )  ⇒  Pair = p <| ( Ada, Ada )
( x = b |> y = c |> Pair = p <| ( first = f <| b, second = s <| c ) ) <|> ( x = w <| Ada ) <|> (
  y = w <| Bob
)  ⇒  Pair = p <| ( first = f <| Ada, second = s <| Bob )
( f = g |> g <|> ( x = w <| Ada ) ) <|> ( f = w <| x = b |> b )  ⇒  Ada
```

A greeting opens `who` and closes `Hello` around the person it receives.

```core-defs
Greet = g <| who = person |> Hello = h <| person
```

```core-runs
Greet <|> (who = w <| Ada)  ⇒  Hello = h <| Ada
```

The name is what is met and the word is what is used, so two openings of one name do not hide each other.

```core-runs
( x = b |> x = c |> Pair = p <| ( first = f <| b, second = s <| c ) ) <|> ( x = w <| Ada ) <|> (
  x = w <| Bob
)  ⇒  Pair = p <| ( first = f <| Ada, second = s <| Bob )
( x = b |> b ) <|> ( b = w <| Ada )                 ⇒  ()
( y = a |> ( x = b |> y = c |> b ) <|> ( x = w <| a ) ) <|> ( y = w <| Ada ) <|> (
  y = w <| Bob
)  ⇒  Ada
```

Either arrow may be written the other way round, with the word still next to the arrow.

```core-runs
( b <| b = x ) <|> ( Ada |> w = x )                 ⇒  Ada
( b <| b = x ) <|> ( x = w <| Ada )                 ⇒  Ada
( x = b |> b ) <|> Ada |> w = x                     ⇒  Ada
( ( c <| c = y ) <| b = x ) <|> ( x = w <| Ada ) <|> ( y = w <| Bob )  ⇒  Bob
Ada |> w = x                                        ⇒  x = w <| Ada
```

It misses another name, an opened name met with an opened name gives `()`, and so does a closed name met with a closed name.

```core-runs
( x = b |> b ) <|> ( y = w <| Ada )                 ⇒  ()
( y = w <| Ada ) <|> ( x = b |> b )                 ⇒  ()
( x = b |> b ) <|> ( y = c |> c )                   ⇒  ()
( x = b |> b ) <|> ( x = c |> c )                   ⇒  ()
( x = w <| Ada ) <|> ( x = v <| Bob )               ⇒  ()
( x = w <| Ada ) <|> ( y = v <| Bob )               ⇒  ()
```

A product of opened names met with a closed name chooses, and an opened name met with a product of closed names selects, for a miss is `()` and `()` in a product is dropped.

```core-runs
( x = b |> b, y = c |> Seen = s <| () ) <|> ( x = w <| Ada )  ⇒  Ada
( x = b |> b, y = c |> Seen = s <| () ) <|> ( y = w <| Ada )  ⇒  Seen = s <| ()
( x = b |> b, y = c |> Seen = s <| () ) <|> ( z = w <| Ada )  ⇒  ()
( x = w <| Ada ) <|> ( x = b |> b, y = c |> Seen = s <| () )  ⇒  Ada
( x = b |> b ) <|> ( x = w <| Ada, y = w <| Bob )   ⇒  Ada
( y = b |> b ) <|> ( x = w <| Ada, y = w <| Bob )   ⇒  Bob
( x = w <| Ada, y = w <| Bob ) <|> ( y = b |> b )   ⇒  Bob
```

A product met with a product meets every one with every other.

```core-runs
( x = b |> b, y = c |> c ) <|> ( x = w <| Ada, y = w <| Bob )  ⇒  ( Ada, Bob )
( x = w <| Ada, y = w <| Bob ) <|> ( x = b |> b, y = c |> c )  ⇒  ( Bob, Ada )
( x = b |> Got = g <| b, y = c |> c ) <|> ( y = w <| Bob, x = w <| Ada )  ⇒  ( Bob, Got = g <| Ada )
( x = b |> b, y = w <| Bob ) <|> ( x = w <| Ada, y = c |> c )  ⇒  ( Ada, Bob )
```

A sum is one of several. A meeting spreads over it on either side.

```core-runs
( x = b |> b ) <|> { x = w <| Ada, x = w <| Bob }   ⇒  { Ada, Bob }
{ x = w <| Ada, x = w <| Bob } <|> ( x = b |> b )   ⇒  { Bob, Ada }
{ x = b |> b, y = c |> c } <|> ( x = w <| Ada )     ⇒  { Ada, () }
{ x = b |> b, y = c |> c } <|> { x = w <| Ada, y = w <| Bob }  ⇒  { Ada, (), (), Bob }
( x = b |> b, y = c |> c ) <|> { x = w <| Ada, y = w <| Bob }  ⇒  { Ada, Bob }
```

A sum is taken apart before a product is, so a sum met with a product chooses once.

```core-runs
{ x = b |> b, y = c |> c } <|> ( x = w <| Ada, y = w <| Bob )  ⇒  { Ada, Bob }
( x = w <| Ada, y = w <| Bob ) <|> { x = b |> b, y = c |> c }  ⇒  { Ada, Bob }
```

A closed name holds a sum whole, so each use of its word chooses for itself.

```core-runs
( x = b |> b ) <|> ( x = w <| { Ada, Bob } )        ⇒  { Ada, Bob }
( x = b |> ( b, b ) ) <|> ( x = w <| { Ada, Bob } )  ⇒
  { ( Ada, Ada ), ( Ada, Bob ), ( Bob, Ada ), ( Bob, Bob ) }
x = w <| { Ada, Bob }                               ⇒  x = w <| { Bob, Ada }
```

`{}` is nothing at all, and whatever meets it or stands in a product with it is `{}`. `()` is the product of nothing, and what meets it is `()`.

```core-runs
( x = b |> b ) <|> {}                               ⇒  {}
{} <|> ( x = w <| Ada )                             ⇒  {}
{} <|> ()                                           ⇒  {}
( Ada, {} )                                         ⇒  {}
( x = b |> b ) <|> ( x = w <| {} )                  ⇒  {}
( x = b |> Ada ) <|> ( x = w <| {} )                ⇒  Ada
( x = b |> b ) <|> ()                               ⇒  ()
() <|> ( x = w <| Ada )                             ⇒  ()
() <|> ()                                           ⇒  ()
( x = b |> b, y = c |> c ) <|> ()                   ⇒  ()
```

The unit of each bracket beside a term is that term, and the order and the grouping do not matter. A product spreads over a sum.

```core-runs
( Ada, () )                 ⇒  Ada
( (), Ada )                 ⇒  Ada
{ Ada, {} }                 ⇒  Ada
{ {}, Ada }                 ⇒  Ada
( Ada, Bob )                ⇒  ( Bob, Ada )
{ Ada, Bob }                ⇒  { Bob, Ada }
( Ada, ( Bob, Cy ) )        ⇒  ( ( Ada, Bob ), Cy )
{ Ada, { Bob, Cy } }        ⇒  { { Ada, Bob }, Cy }
( Ada )                     ⇒  Ada
{ Ada }                     ⇒  Ada
( Ada, { Bob, Cy } )        ⇒  { ( Ada, Bob ), ( Ada, Cy ) }
( { Ada, Bob }, { Ada, Cy } )  ⇒
  { ( Ada, Ada ), ( Ada, Cy ), ( Bob, Ada ), ( Bob, Cy ) }
{ Ada, Ada }                ⇒  { Ada, Ada }
```

## A closed name that holds itself

Inside a closed name its word means the closed name, so a thing may hold itself, and goes on with itself by opening its own name. A number is `Zero = z <| ()`, or `Succ` holding a number, and `Down` counts down to nothing.

```core-defs
Down = self <| (
  Zero = z |> Zero = v <| ()
  Succ = n |> ( Down = go |> go <|> n ) <|> self
)
```

A bare `Down` is what the entry holds, the two arms, with `self` standing for the entry. Met with a number it chooses, and the arm for `Succ` opens the entry again and meets what it holds with the number inside. Each line runs to what the next runs to.

```core-runs
Down <|> ( Succ = s <| Zero = z <| () )  ⇒
  ( Down = go |> go <|> ( Zero = z <| () ) ) <|> ( Down = self <| (
    Zero = z |> Zero = v <| ()
    Succ = n |> ( Down = go |> go <|> n ) <|> self
  ) )
( Down = go |> go <|> ( Zero = z <| () ) ) <|> ( Down = self <| (
  Zero = z |> Zero = v <| ()
  Succ = n |> ( Down = go |> go <|> n ) <|> self
) )  ⇒  Down <|> ( Zero = z <| () )
Down <|> ( Zero = z <| () )  ⇒  Zero = v <| ()
Down <|> ( Succ = s <| Succ = s <| Zero = z <| () )  ⇒  Zero = v <| ()
```

```core-defs
Two = v <| Succ = s <| Succ = s <| Zero = z <| ()
Double = self <| (
  Zero = z |> Zero = v <| ()
  Succ = n |> Succ = s <| Succ = s <| ( Double = go |> go <|> n ) <|> self
)
```

```core-runs
Double <|> ( Zero = z <| () )  ⇒  Zero = v <| ()
Double <|> Two                 ⇒  Succ = s <| Succ = s <| Two
Double <|> Ada                 ⇒  ()
Two <|> Down                   ⇒  Zero = v <| ()
```

A closed name that holds itself may hold what has no end. It is opened only as far as it is met.

```core-defs
One = v <| One = v <| ()
Ones = self <| ( Head <| One, Tail <| self )
```

```core-runs
( Head = h |> h ) <|> Ones                                    ⇒  One
( Tail = t |> ( Ones = o |> ( Head = h |> h ) <|> o ) <|> t ) <|> Ones  ⇒  One
( Tail = t |> ( Ones = o |> o ) <|> t ) <|> Ones              ⇒  Ones
( Tail = t |> t ) <|> Ones  ⇒  Ones = self <| ( Head <| One, Tail <| self )
```

Inside the body of an opened name, a closed name that uses its own word is not met, and it runs when the opened name is.

```core-runs
x = n |> ( Double = go |> go <|> n ) <|> ( Double = self <| ( Succ = m |> self ) )  ⇒
  x = n |> ( Double = go |> go <|> n ) <|> ( Double = self <| ( Succ = m |> self ) )
( x = n |> Double <|> n ) <|> ( x = w <| Two )  ⇒  Succ = s <| Succ = s <| Two
( x = n |> Double <|> ( Succ = s <| n ) ) <|> ( x = w <| Zero = z <| () )  ⇒  Two
```

## Booleans

```core-defs
True <| True <| ()
False <| False <| ()
Not <| (True |> False, False |> True)
And <| left = a |> right = b |> (True |> b, False |> False) <|> a
Nand <| left = a |> right = b |> Not <|> (And <|> (left <| a) <|> (right <| b))
```

```core-runs
Not <|> True ⇒ False
Not <|> False ⇒ True
And <|> (left <| True) <|> (right <| True) ⇒ True
And <|> (left <| True) <|> (right <| False) ⇒ False
And <|> (left <| False) <|> (right <| True) ⇒ False
And <|> (left <| False) <|> (right <| False) ⇒ False
Nand <|> (left <| True) <|> (right <| True) ⇒ False
Nand <|> (left <| True) <|> (right <| False) ⇒ True
Nand <|> (left <| False) <|> (right <| True) ⇒ True
Nand <|> (left <| False) <|> (right <| False) ⇒ True
(outer = x |> (x |> x) <|> (x <| Bob)) <|> (outer <| Ada) ⇒ Ada
(outer = x |> (x = y |> y) <|> (x <| x)) <|> (outer <| Ada) ⇒ Ada
```
