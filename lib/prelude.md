# Prelude

## Numbers

A number is `Zero <| ()`, or `Succ` holding a number. `Add` adds `right` to `left`, and `Compare` gives `Less <| ()`, `Same <| ()` or `More <| ()` as `left` is less than, the same as or more than `right`.

```core-defs
Three <| Succ <| Two
Add <| Again <|> (step <| self |> left |> right |> {
  Zero |> right
  Succ |> Succ <| self <|> (left <| Succ) <|> (right <| right)
} <|> left)
Compare <| Again <|> (step <| self |> left |> right |> {
  Zero |> { Zero |> Same <| (), Succ |> Less <| () } <|> right
  Succ |> (smaller |> {
    Zero |> More <| ()
    Succ |> self <|> (left <| smaller) <|> (right <| Succ)
  } <|> right) <|> (smaller <| Succ)
} <|> left)
```

```core-runs
Add <|> (left <| Zero <| ()) <|> (right <| Two)  ⇒  Two
Add <|> (left <| Two) <|> (right <| Three)  ⇒  Succ <| Succ <| Three
Add <|> (left <| Three) <|> (right <| Two)  ⇒  Add <|> (left <| Two) <|> (right <| Three)
Compare <|> (left <| Two) <|> (right <| Three)  ⇒  Less <| ()
Compare <|> (left <| Three) <|> (right <| Three)  ⇒  Same <| ()
Compare <|> (left <| Three) <|> (right <| Zero <| ())  ⇒  More <| ()
```

## Programs

`AddTwo` reads two numbers and prints their sum. `SumIn` reads numbers and adds them to `total` until it reads zero.

```core-defs
AddTwo <| Sequence <|> (run <| Perform <|> (asked <| Input <| ())) <|> (next <| (
  reply |> (first |> Sequence <|> (run <| Perform <|> (asked <| Input <| ())) <|> (next <| (
    reply |> Perform <|> (asked <| Print <| Add <|> (left <| first) <|> (right <| reply))
  ))) <|> (first <| reply)
))
SumIn <| Again <|> (step <| self |> total |> Sequence <|> (
  run <| Perform <|> (asked <| Input <| ())
) <|> (next <| (
  reply |> {
    Zero |> Done <| total
    Succ |> self <|> (total <| Add <|> (left <| total) <|> (right <| reply))
  } <|> reply
)))
```

```core-runs
Host <|> (inputs <| Cons <| (head <| Two, tail <| Cons <| (head <| Three, tail <| Nil <| ()))) <|>
  AddTwo  ⇒  Printed <| (line <| Succ <| Succ <| Three, then <| Gave <| ())
Host <|> (inputs <| Cons <| (head <| Two, tail <| Nil <| ())) <|> AddTwo  ⇒
  Answer <|> (reply <| Two) <|> AddTwo
Host <|> (inputs <| Cons <| (
  head <| Two
  tail <| Cons <| (head <| Three, tail <| Cons <| (head <| Zero <| (), tail <| Nil <| ()))
)) <|> (SumIn <|> (total <| Zero <| ()))  ⇒  Gave <| Succ <| Succ <| Three
```
