# The host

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
WithInput = f |> Sequence <| (
  Perform <| (Input <| Int)
  reply |> (x |> Finish <| (f <| x)) <| (Int <| reply)
)
```

- `Input <| T` asks for a value of type `T`. The host answers with `T <| v`: the reply is checked by the type the request names, and that check is an application like any other. For now the host has only `Int`s to give.
- `Print` writes a line. `Read` gives the bytes of a file and fails when it is not there. `Write` replaces them, or makes the file. An argument that is not what the operation takes fails.
- The host reads and writes bytes and nothing else. What the bytes mean is a function written in the core.
- A handler of the program can answer these operations itself, and then the host never sees them.

**Running early.** Input needs nothing of its own in the core. A program that needs input performs `Input`, and running it stops at that request with what could be decided already done inside `k`: that is the residual program. Answering is applying `k` to the reply, and the program runs on. Since the order in which steps are taken does not matter, answering a residual gives what answering the program before running it gives.

`host t ⇒ r` runs `t` with the host answering its requests and says what it ends with: `r` when it finishes with `r`, `fails` when it fails, or the request it stopped at when the host has no answer for it. The lines under it give the host what it starts with and say what it must have done: `input v` is the next answer to an input request, `file "p" = "t"` is a file there at the start, holding the text in UTF-8, `prints "line"` lists the lines printed, all of them and in order, and `wrote "p" = "t"` says a file holds that text in UTF-8 at the end.

```core-runs
WithInput <| Int                       ⇒
  Second <| (Input <| Int, reply |> (x |> Finish <| x) <| (Int <| reply))
  then input = 7                       ⇒  Finish <| 7
host WithInput <| Int                  ⇒
  Second <| (Input <| Int, reply |> (x |> Finish <| x) <| (Int <| reply))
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

## Bytes and texts

A list is `First <| ()` when it is empty and `Second <| (head, tail)` otherwise. A character is a Unicode code point, an `Int` from 0 to 1114111, and a text is a list of characters. A byte is an `Int` from 0 to 255.

```core-runs
"ab"   ⇒  Second <| (97, Second <| (98, First <| ()))
```

## Running early, by example

`WithInput <| f` asks the host for an `Int`, checks the reply with `Int`, and finishes with `f` of what passed the check. That check waits for the answer: it stays in the rest of the request. A function whose argument waits for an answer is still run inside: what its body can decide without the argument is decided. Inside `f` the reply is known to have passed `Int`, so a check `Int` on it there gives it back before the answer comes.

```core-runs
WithInput <| Nat             ⇒  Second <| (
  Input <| Int
  reply |> (x |> Finish <| (Nat <| x)) <| (Int <| reply)
)
  then input = 7             ⇒  fails
WithInput <| Small                                        ⇒  Second <| (
  Input <| Int
  reply |> (x |> Finish <| (((a, b) |> a) <| (Holds <| (Less <| (x, 10))))) <| (Int <| reply)
)
  then input = 3                                          ⇒  Finish <| 3
  then input = 30                                         ⇒  fails
WithInput <| (x |> PairOf <| (Int, Small) <| (x, 3))      ⇒
  Second <| (Input <| Int, reply |> (x |> Finish <| (x, 3)) <| (Int <| reply))
WithInput <| (n |> (x |> IntAdd <| (1, 2)) <| (Small <| n))   ⇒  Second <| (
  Input <| Int
  reply |> (
    n |> Finish <| ((x |> 3) <| (((a, b) |> a) <| (Holds <| (Less <| (n, 10)))))
  ) <| (Int <| reply)
)
  then input = 5                                              ⇒  Finish <| 3
  then input = 30                                             ⇒  fails
WithInput <| (a |> Times <| (a, Two))  ⇒  Second <| (
  Input <| Int
  reply |> (a |> Finish <| (IntAdd <| (a, IntAdd <| (a, 0)))) <| (Int <| reply)
)
  then input = 5                      ⇒  Finish <| 10
WithInput <| SumTo                    ⇒  Second <| (
  Input <| Int
  reply |> (n |> Finish <| (SumTo <| n)) <| (Int <| reply)
)
  then input = 4                      ⇒  Finish <| 10
  then input = -4                     ⇒  Finish <| 0
WithInput <| (n |> Handle <| (AddTen, Perform <| n))           ⇒  Second <| (
  Input <| Int
  reply |> (n |> Finish <| ((x |> x) <| (IntAdd <| (n, 10)))) <| (Int <| reply)
)
  then input = 5                                               ⇒  Finish <| 15
WithInput <| (n |> Equal <| (n, 4))   ⇒  Second <| (
  Input <| Int
  reply |> (n |> Finish <| (Equal <| (n, 4))) <| (Int <| reply)
)
  then input = 4                      ⇒  Finish <| (First <| (4, 4))
  then input = 5                      ⇒  Finish <| (Second <| (5, 4))
```
