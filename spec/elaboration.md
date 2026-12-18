# Elaboration

What is fixed by the rest may be left out. These are not equations of the core: they relate what is written to the core program it stands for.

```
I1  f[v]                    ≡  f <| T <| v       when f = (A: Type) |> (x: A) |> … and v: T
I2  x = v                   ≡  x: T = v          when v: T
I3  A  in a header          ≡  A: Type           when A stands after a colon
I4  E  in a header          ≡  E: Effect         when E stands inside an arrow
```

A generic is a stage of its own, a function of a type that gives a function of values. I1 says a stage that the later ones fix is applied for you. `Same[A = Int, 1]` writes that stage by name. In `(A: Type, x: A) |> x` the type is an item of a pair and is always written.

`(A: Type, x: A)` is a dependent product: once `x` is given, `A` has one possible value. The core has every slot written; these four say when the writing may be dropped, and inference is the relation from what is written to the core. A slot that nothing fixes must be written, and leaving it out is a compile-time error.

## The colon

The colon has two uses, and neither is core:

- `x: T` tells the checker what a slot holds. It is an annotation, and belongs to elaboration.
- `A: x` names a case instead of counting to it. It is another spelling, and belongs to sugar.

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

## Types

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

## Opening labels

For an untyped call with one unnamed argument, a directly visible opening supplies the label.
A named definition whose body starts with an opening also supplies it. A word bound by an enclosing
arrow takes precedence over a definition of the same spelling.

```surface-defs
Welcome <| who = p |> Greet[p]
```

```surface-translates
Greet[Ada] ⇒ Greet <|> (who <| Ada)
```

```surface-runs
Welcome[Ada] ⇒ Hello <| Ada
Greet[Greet[Ada]] ⇒ Hello <| Hello <| Ada
```

```surface-refuses
Not[True]
who = Greet |> Greet[Ada]
Greet[]
```
