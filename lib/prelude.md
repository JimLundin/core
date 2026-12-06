# Prelude

```core-defs
Left = (a, b) |> a
Coin = { a |> First <| (Unit <| a), b |> Second <| (Unit <| b) }
Append = (xs, ys) |> {
  n |> ys
  (h, t) |> Second <| (h, Append <| (t, ys))
} <| xs

Char = c |> Left <| (Holds <| (AtMost <| (
  Left <| (Holds <| (AtLeast <| (Int <| c, 0)))
  1114111
)))
Text = {
  n |> First <| (Unit <| n)
  (c, t) |> Second <| (Char <| c, Text <| t)
}
TextJoin = {
  n |> First <| ()
  (t, rest) |> Append <| (t, TextJoin <| rest)
}
TextLength = {
  n |> 0
  (c, t) |> IntAdd <| (1, TextLength <| t)
}
TextFirst = {
  n |> {} <| ()
  (c, t) |> Second <| (c, First <| ())
}
TextSame = (s, t) |> {
  n |> { m |> First <| (), e |> Second <| () } <| t
  (c, r) |> {
    m |> Second <| ()
    (d, q) |> { y |> TextSame <| (r, q), z |> Second <| () } <| (Equal <| (c, d))
  } <| t
} <| s
TextEqual = (s, t) |> {
  y |> First <| (s, t)
  n |> Second <| (s, t)
} <| (TextSame <| (s, t))
IntDigits = n |> {
  (x, y) |> Second <| (IntAdd <| (48, x), First <| ())
  (x, y) |> Append <| (
    IntDigits <| (IntDiv <| (x, 10))
    Second <| (IntAdd <| (48, IntMod <| (x, 10)), First <| ())
  )
} <| (Less <| (n, 10))
IntText = n |> {
  (x, y) |> Second <| (45, IntDigits <| (IntSub <| (0, x)))
  (x, y) |> IntDigits <| x
} <| (Less <| (Int <| n, 0))

Byte = b |> Left <| (Holds <| (AtMost <| (
  Left <| (Holds <| (AtLeast <| (Int <| b, 0)))
  255
)))
Bytes = {
  n |> First <| (Unit <| n)
  (b, t) |> Second <| (Byte <| b, Bytes <| t)
}
Follow = c |> IntSub <| (
  Left <| (Holds <| (Less <| (
    Left <| (Holds <| (AtLeast <| (Int <| c, 128)))
    192
  )))
  128
)
Utf8Lead = b |> {
  (x, y) |> First <| (x, (0, 0))
  (x, y) |> {
    (x, y) |> {} <| ()
    (x, y) |> {
      (x, y) |> Second <| (1, IntSub <| (x, 192))
      (x, y) |> {
        (x, y) |> Second <| (2, IntSub <| (x, 224))
        (x, y) |> {
          (x, y) |> Second <| (3, IntSub <| (x, 240))
          (x, y) |> {} <| ()
        } <| (Less <| (x, 248))
      } <| (Less <| (x, 240))
    } <| (Less <| (x, 224))
  } <| (Less <| (x, 192))
} <| (Less <| (Byte <| b, 128))
Utf8More = (need, acc) |> {
  z |> First <| (Char <| acc, (0, 0))
  m |> Second <| (IntSub <| (need, 1), acc)
} <| (Equal <| (need, 1))
Utf8Step = (s, b) |> ((need, acc) |> {
  z |> Utf8Lead <| b
  m |> Utf8More <| (need, IntAdd <| (IntMul <| (acc, 64), Follow <| b))
} <| (Equal <| (need, 0))) <| s
Utf8End = (need, acc) |> {
  z |> First <| ()
  m |> {} <| ()
} <| (Equal <| (need, 0))
Utf8Go = (s, bs) |> {
  n |> Utf8End <| s
  (b, t) |> {
    (c, r) |> Second <| (c, Utf8Go <| (r, t))
    r |> Utf8Go <| (r, t)
  } <| (Utf8Step <| (s, b))
} <| bs
FromUtf8 = bs |> Utf8Go <| ((0, 0), bs)
Utf8Low = (x, rest) |> Second <| (IntAdd <| (128, IntMod <| (x, 64)), rest)
Utf8Char = c |> {
  (x, y) |> Second <| (x, First <| ())
  (x, y) |> {
    (x, y) |> Second <| (
      IntAdd <| (192, IntDiv <| (x, 64))
      Utf8Low <| (x, First <| ())
    )
    (x, y) |> {
      (x, y) |> Second <| (
        IntAdd <| (224, IntDiv <| (x, 4096))
        Utf8Low <| (IntDiv <| (x, 64), Utf8Low <| (x, First <| ()))
      )
      (x, y) |> Second <| (
        IntAdd <| (240, IntDiv <| (x, 262144))
        Utf8Low <| (
          IntDiv <| (x, 4096)
          Utf8Low <| (IntDiv <| (x, 64), Utf8Low <| (x, First <| ()))
        )
      )
    } <| (Less <| (x, 65536))
  } <| (Less <| (x, 2048))
} <| (Less <| (Char <| c, 128))
ToUtf8 = {
  n |> First <| ()
  (c, t) |> Append <| (Utf8Char <| c, ToUtf8 <| t)
}

ReadAs = (decode, path) |> Sequence <| (
  Perform <| (Read <| path)
  b |> Finish <| (decode <| b)
)
WriteAs = (encode, path) |> (v |> Perform <| (Write <| (path, encode <| v)))
ReadText = path |> ReadAs <| (FromUtf8, path)
WriteText = path |> WriteAs <| (ToUtf8, path)
PrintText = line |> Perform <| (Print <| (ToUtf8 <| line))

Greet = u |> Sequence <| (
  ReadText <| "name.txt"
  name |> PrintText <| (Append <| ("Hello, ", name))
)
Copy = (from, to) |> Sequence <| (
  Perform <| (Read <| from)
  b |> Perform <| (Write <| (to, b))
)
AddTwo = u |> Sequence <| (
  Perform <| (Input <| Int)
  a |> Sequence <| (
    Perform <| (Input <| Int)
    b |> PrintText <| (IntText <| (IntAdd <| (a, b)))
  )
)
SumIn = acc |> Sequence <| (
  Perform <| (Input <| Int)
  x |> {
    z |> Finish <| acc
    n |> SumIn <| (IntAdd <| (acc, x))
  } <| (Equal <| (x, 0))
)
```

```core-runs
Coin <| (Second <| ())                                        ⇒  Second <| ()
Coin <| (Second <| 1)                                         ⇒  fails
Append <| (Second <| (1, First <| ()), Second <| (2, First <| ()))  ⇒
  Second <| (1, Second <| (2, First <| ()))
Text <| "abc"                                                 ⇒  "abc"
Text <| 3                                                     ⇒  fails
Text <| (Second <| (-1, First <| ()))                         ⇒  fails
TextJoin <| (Second <| ("a ", Second <| ("b", First <| ())))  ⇒  "a b"
TextLength <| "abc"                                           ⇒  3
TextFirst <| "abc"                                            ⇒  "a"
TextFirst <| ""                                               ⇒  fails
TextEqual <| ("ab", "ab")                                     ⇒  First <| ("ab", "ab")
TextEqual <| ("ab", "abc")                                    ⇒  Second <| ("ab", "abc")
TextEqual <| ("ab", "ac")                                     ⇒  Second <| ("ab", "ac")
IntText <| 0                                                  ⇒  "0"
IntText <| 1907                                               ⇒  "1907"
IntText <| -45                                                ⇒  "-45"
Bytes <| (Second <| (255, First <| ()))                       ⇒  Second <| (255, First <| ())
Bytes <| (Second <| (256, First <| ()))                       ⇒  fails
ToUtf8 <| "aÅ€😀"  ⇒  Second <| (
  97
  Second <| (
    195
    Second <| (
      133
      Second <| (
        226
        Second <| (
          130
          Second <| (
            172
            Second <| (
              240
              Second <| (
                159
                Second <| (
                  152
                  Second <| (
                    128
                    First <| ()
                  )
                )
              )
            )
          )
        )
      )
    )
  )
)
FromUtf8 <| (ToUtf8 <| "aÅ€😀")                               ⇒  "aÅ€😀"
FromUtf8 <| (Second <| (195, First <| ()))                    ⇒  fails
FromUtf8 <| (Second <| (133, First <| ()))                    ⇒  fails
FromUtf8 <| (Second <| (195, Second <| (65, First <| ())))    ⇒  fails
host Greet <| ()                                              ⇒  ()
  file "name.txt" = "Åsa"
  prints "Hello, Åsa"
host Greet <| ()                                              ⇒  fails
host Copy <| ("a.txt", "b.txt")                               ⇒  ()
  file "a.txt" = "naïve €5"
  wrote "b.txt" = "naïve €5"
host WriteText <| "out.txt" <| "日本 😀"                       ⇒  ()
  wrote "out.txt" = "日本 😀"
host AddTwo <| ()                                             ⇒  ()
  input 30
  input -72
  prints "-42"
host SumIn <| 0                                               ⇒  12
  input 5
  input 7
  input 0
host PrintText <| "😀"                                        ⇒  ()
  prints "😀"
host Perform <| (Print <| "😀")                                ⇒  fails
Handle <| (Quiet, ReadText <| "a.txt")                        ⇒  fails
Handle <| ({ v |> v, (o, k) |> k <| (First <| ()) }, ReadText <| "a.txt")  ⇒  ""
Handle <| ({ v |> v, (o, k) |> k <| 5 }, ReadText <| "a.txt")  ⇒  fails
host Perform <| (Write <| ("a.txt", "€"))                     ⇒  fails
```
