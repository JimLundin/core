# The host

The host is what runs a program. A program is a run, `Done <| v` or `Ask <| (operation <| o, rest <| k)`, and the host answers the requests that reach it with its own effect. It is not part of the core.

```
Input <| ()     asks for a number, and is answered with the next input
Print <| v      shows v, and is answered with ()
```

## In the core

The host is given its inputs as a list, `Nil <| ()` or `Cons <| (head <| n, tail <| more)`. It gives what it did: `Printed <| (line <| v, then <| more)` for each print, in order, and `Gave <| v` when the run is finished with `v`. When the run asks for an input and none is left, the host gives the request it stopped at, and a request for an operation it does not have gives nothing.

```core-defs
Host <| Again <|> (step <| self |> inputs |> {
  Done |> Gave <| Done
  Ask |> {
    Input |> {
      Nil |> Ask <| Ask
      Cons |> self <|> (inputs <| (tail |> tail) <|> Cons) <|> (
        (rest |> rest) <|> Ask <|> (reply <| (head |> head) <|> Cons)
      )
    } <|> inputs
    Print |> Printed <| (
      line <| Print
      then <| self <|> (inputs <| inputs) <|> ((rest |> rest) <|> Ask <|> (reply <| ()))
    )
  } <|> ((operation |> operation) <|> Ask)
})
```

```core-runs
Host <|> (inputs <| Nil <| ()) <|> (Done <| Two)  ⇒  Gave <| Two
Host <|> (inputs <| Nil <| ()) <|> (Perform <|> (asked <| Print <| Two))  ⇒
  Printed <| (line <| Two, then <| Gave <| ())
Host <|> (inputs <| Cons <| (head <| Two, tail <| Nil <| ())) <|>
  (Perform <|> (asked <| Input <| ()))  ⇒  Gave <| Two
Host <|> (inputs <| Nil <| ()) <|> (Perform <|> (asked <| Input <| ()))  ⇒
  Perform <|> (asked <| Input <| ())
Host <|> (inputs <| Nil <| ()) <|> (Perform <|> (asked <| Ping))  ⇒  ()
```

A handler of the program can answer these operations itself, and then the host never sees them.

```core-runs
Host <|> (inputs <| Nil <| ()) <|> (Handle <|> (run <| Perform <|> (asked <| Input <| ())) <|> (
  handler <| { Done |> Done <| Done, Ask |> (rest |> rest) <|> Ask <|> (reply <| Two) }
))  ⇒  Gave <| Two
```

## Running early

A program that needs input performs `Input`, and running it stops at that request with what could be decided already done inside `rest`. Answering is meeting `rest` with the reply, and the program runs on to what answering it before running gives.

```core-defs
Answer <| reply |> Ask |> (rest |> rest) <|> Ask <|> (reply <| reply)
DoubleNext <| Sequence <|> (run <| Perform <|> (asked <| Input <| ())) <|> (next <| (
  reply |> Done <| Double <|> (Succ <| reply)
))
```

```core-runs
DoubleNext  ⇒
  Ask <| (
    operation <| Input <| ()
    rest <| (reply |> Done <| Succ <| Succ <| Double <|> reply)
  )
Answer <|> (reply <| Two) <|> DoubleNext  ⇒  Done <| Double <|> (Succ <| Two)
Host <|> (inputs <| Cons <| (head <| Two, tail <| Nil <| ())) <|> DoubleNext  ⇒
  Gave <| Double <|> (Succ <| Two)
Host <|> (inputs <| Nil <| ()) <|> DoubleNext  ⇒  DoubleNext
```
