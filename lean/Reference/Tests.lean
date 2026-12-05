import Reference.Effects
import Reference.Host
import Reference.Check

namespace Core

namespace Tests

def zero : Raw := .app .first .unit

def succ (n : Raw) : Raw := .app .second n

def two : Raw := succ (succ zero)

def three : Raw := succ two

def one : Raw := succ zero

def natBody : Raw :=
  .block (.fn (.app .first (.app .unitMap (.name 0))))
    (.fn (.app .second (.app (.name 1) (.name 0))))

def nat : Raw := .define natBody natBody

def addBody : Raw :=
  .fnPair (.app
    (.block (.fn (.name 1)) (.fn (succ (.app (.name 3) (.pair (.name 0) (.name 1))))))
    (.name 1))

def addNat : Raw := .define addBody addBody

example : (Raw.app nat two).run 200 = two := by decide

example : (Raw.app nat (succ (.lit 7))).run 200 = .fail := by decide

example : (Raw.app addNat (.pair two two)).run 400 = succ (succ two) := by decide

example : (Raw.app addNat (.pair two (.name 0))).run 400 = succ (succ (.name 0)) := by decide

def nil : Raw := .app .first .unit

def cons (head tail : Raw) : Raw := .app .second (.pair head tail)

def sumBody : Raw :=
  .block (.fn (.lit 0)) (.fnPair (.app (.op .intAdd) (.pair (.name 1) (.app (.name 2) (.name 0)))))

def sum : Raw := .define sumBody sumBody

def oneTwoThreeList : Raw := cons (.lit 1) (cons (.lit 2) (cons (.lit 3) nil))

example : (Raw.app sum oneTwoThreeList).run 400 = .lit 6 := by decide

def ask (body : Raw) : Raw := .app .second (.pair Raw.input (.fn body))

def asked (body : Raw) : Raw := .app .second (.pair Raw.input (.fnOf .int body))

example : (ask (Raw.app sum (cons (.name 0) oneTwoThreeList))).run 400 =
    asked (.app (.op .intAdd) (.pair (.reply .int 0) (.lit 6))) := by decide

example : (((ask (Raw.app sum (cons (.name 0) oneTwoThreeList))).run 400).answer (.lit 10)).map
    (·.run 20) = some (.lit 16) := by decide

example : (Raw.app (.fn (Raw.app sum (cons (.name 0) oneTwoThreeList))) (.lit 10)).run 400 =
    .lit 16 := by decide

def holds : Raw := .block (.fn (.name 0)) .noArms

def small : Raw :=
  .fn (.app (.fnPair (.name 1))
    (.app holds (.app (.op .less) (.pair (.app .int (.name 0)) (.lit 10)))))

def pairOf (a b : Raw) : Raw :=
  .fnPair (.pair (.app ((a.lift 0).lift 0) (.name 1)) (.app ((b.lift 0).lift 0) (.name 0)))

def eitherOf (a b : Raw) : Raw :=
  .block (.fn (.app .first (.app (a.lift 0) (.name 0))))
    (.fn (.app .second (.app (b.lift 0) (.name 0))))

def arrowOf (a b : Raw) : Raw :=
  .fn (.fn (.app ((b.lift 0).lift 0) (.app (.name 1) (.app ((a.lift 0).lift 0) (.name 0)))))

def tupleBody : Raw :=
  .block (.fn .unitMap) (.fn (pairOf .int (.app (.name 1) (.name 0))))

def tuple : Raw := .define tupleBody tupleBody

def oneTwoThree : Raw := .pair (.lit 1) (.pair (.lit 2) (.pair (.lit 3) .unit))

def oneTwo : Raw := .pair (.lit 1) (.pair (.lit 2) .unit)

example : (Raw.app small (.lit 3)).run 20 = .lit 3 := by decide

example : (Raw.app small (.lit 30)).run 20 = .fail := by decide

example : (ask (Raw.app small (.name 0))).run 20 =
    asked (.app (.fnPair (.name 1))
      (.app holds (.app (.op .less) (.pair (.reply .int 0) (.lit 10))))) := by decide

example : (((ask (Raw.app small (.name 0))).run 20).answer (.lit 3)).map (·.run 20) =
    some (.lit 3) := by decide

example : (((ask (Raw.app small (.name 0))).run 20).answer (.lit 30)).map (·.run 20) =
    some .fail := by decide

example : ((ask (Raw.app small (.name 0))).run 20).answer .unit = none := by decide

example : (Raw.app (.fnOf .int (.reply .int 0)) .unit).run 20 = .fail := by decide

example : (Raw.app small .unit).run 20 = .fail := by decide

example : (ask (Raw.app nat (.name 0))).run 20 = asked .fail := by decide

example : (ask (Raw.app .unitMap (.pair (.name 0) (.lit 1)))).run 20 = asked .fail := by decide

example : (Raw.app (pairOf .int small) (.pair (.lit 7) (.lit 3))).run 20 =
    .pair (.lit 7) (.lit 3) := by decide

example : (Raw.app (pairOf .int small) (.pair (.lit 7) (.lit 30))).run 20 = .fail := by decide

example : (Raw.app (eitherOf .int .unitMap) (.app .second .unit)).run 20 =
    .app .second .unit := by decide

example : (Raw.app (.app (arrowOf .int small) (.fn (.app (.op .intAdd) (.pair (.name 0) (.lit 1)))))
    (.lit 2)).run 40 = .lit 3 := by decide

example : (Raw.app (.app (arrowOf .int small) (.fn (.app (.op .intAdd) (.pair (.name 0) (.lit 1)))))
    (.lit 20)).run 40 = .fail := by decide

example : (Raw.app (.app tuple three) oneTwoThree).run 400 = oneTwoThree := by decide

example : (Raw.app (.app tuple three) oneTwo).run 400 = .fail := by decide

def addTen : Raw :=
  .block (.fn (.name 0)) (.fnPair (.app (.name 0) (.app (.op .intAdd) (.pair (.name 1) (.lit 10)))))

def askTwice : Raw :=
  .app Effects.sequence (.pair (.app Effects.perform (.lit 1)) (.fn
    (.app Effects.sequence (.pair (.app Effects.perform (.lit 2))
      (.fn (.app Effects.finish (.app (.op .intAdd) (.pair (.name 1) (.name 0)))))))))

example : (Raw.app Effects.handle (.pair addTen askTwice)).run 400 = .lit 23 := by decide

example : (Raw.app Effects.handle (.pair (Effects.otherwise (.lit 0))
    (.app Effects.test (.app (.op .less) (.pair (.lit 2) (.lit 1)))))).run 400 =
    .lit 0 := by decide

example : (Raw.app Effects.handle (.pair (Effects.otherwise (.lit 0))
    (.app Effects.test (.app (.op .less) (.pair (.lit 1) (.lit 2)))))).run 400 =
    .pair (.lit 1) (.lit 2) := by decide

example : natBody.onSmallerParts = true := by decide

example : addBody.onSmallerParts = true := by decide

example : sumBody.onSmallerParts = true := by decide

example : tupleBody.onSmallerParts = true := by decide

example : Effects.sequenceBody.onSmallerParts = true := by decide

example : Effects.handleBody.onSmallerParts = true := by decide

example : Effects.handleFirstBody.onSmallerParts = true := by decide

example : (Raw.app Effects.handle (.pair addTen askTwice)).wellFounded = true := by decide

def foreverBody : Raw := .fn (.app (.name 1) (.app (.op .intAdd) (.pair (.name 0) (.lit 1))))

example : foreverBody.onSmallerParts = false := by decide

example : (Raw.define foreverBody (.app (.name 0) (.lit 0))).wellFounded = false := by decide

example : (Raw.fn (Raw.define foreverBody (.name 0))).wellFounded = false := by decide

def countdownBody : Raw := .fn (.app (.name 1) (.app (.op .intSub) (.pair (.name 0) (.lit 1))))

example : countdownBody.onSmallerParts = false := by decide

example : (Raw.fn (.app (.fn (.app (.name 2) (.name 0))) (.name 0))).onSmallerParts = false := by
  decide

example : (Raw.fn (.app .second (.pair (.name 0) (.app (.name 1) (.name 0))))).onSmallerParts =
    false := by decide

def askForever : Raw := .fn (.app .second (.pair (.name 0) (.fn (.app (.name 2) (.name 0)))))

example : askForever.onSmallerParts = false := by decide

example : askForever.asksBetween = true := by decide

def askAgain (arg : Raw) : Raw := .fn (.app .second (.pair (.name 0) (.fn (.app (.name 2) arg))))

def askPair : Raw := askAgain (.pair (.name 0) (.lit 1))

example : askPair.asksBetween = true := by decide

example : (Raw.app (.define askPair askPair) (.lit 5)).run 400 =
    .app .second (.pair (.lit 5)
      (.fn (.app (.define askPair askPair) (.pair (.name 0) (.lit 1))))) := by
  decide

example : (Raw.app (.define (askAgain (.name 1)) (askAgain (.name 1))) (.lit 5)).run 400 =
    .app .second (.pair (.lit 5) (.fn (.app (.define (askAgain (.name 1)) (askAgain (.name 1)))
      (.lit 5)))) := by decide

example : (Raw.fn (.pair (.name 0) (.name 1))).onSmallerParts = false := by decide

example : (Raw.fnPair (.app (.name 2) (.pair (.name 0) (.name 1)))).onSmallerParts = false := by
  decide

def triangleBody : Raw :=
  .fn (.app
    (.block
      (.fnPair (.app (.op .intAdd) (.pair (.name 1)
        (.app (.name 3) (.app (.op .intSub) (.pair (.name 1) (.lit 1)))))))
      (.fn (.lit 0)))
    (.app (.op .greater) (.pair (.name 0) (.lit 0))))

example : triangleBody.onSmallerParts = true := by decide

example : (Raw.app (.define triangleBody triangleBody) (.lit 4)).run 400 = .lit 10 := by decide

def untestedBody : Raw :=
  .fn (.app
    (.block
      (.fnPair (.app (.op .intAdd) (.pair (.name 1)
        (.app (.name 3) (.app (.op .intSub) (.pair (.name 2) (.lit 1)))))))
      (.fn (.lit 0)))
    (.app (.op .greater) (.pair (.name 0) (.lit 0))))

example : untestedBody.onSmallerParts = false := by decide

def leftDownBody : Raw :=
  .fn (.app (.name 1) (.app (.op .intSub)
    (.pair (.app (.fnPair (.name 1)) (.app holds (.app (.op .greater) (.pair (.name 0) (.lit 0)))))
      (.lit 1))))

example : leftDownBody.onSmallerParts = true := by decide

example : (Raw.app (.define leftDownBody leftDownBody) (.lit 3)).run 400 = .fail := by decide

def leftUpBody : Raw :=
  .fn (.app (.name 1) (.app (.op .intAdd)
    (.pair (.app (.fnPair (.name 1)) (.app holds (.app (.op .greater) (.pair (.name 0) (.lit 0)))))
      (.lit 1))))

example : leftUpBody.onSmallerParts = false := by decide

def upToBody : Raw :=
  .fn (.app (.name 1) (.app (.op .intAdd)
    (.pair (.app (.fnPair (.name 1)) (.app holds (.app (.op .less) (.pair (.name 0) (.lit 10)))))
      (.lit 1))))

example : upToBody.onSmallerParts = true := by decide

def rangeBody (keep : Bool) : Raw :=
  .fnPair (.app
    (.block
      (.fnPair (.app (.name 4) (.pair (.app (.op .intSub) (.pair (.name 1) (.lit 1)))
        (if keep then .name 0 else .app (.op .intSub) (.pair (.name 0) (.lit 1))))))
      (.fn (.lit 0)))
    (.app (.op .greater) (.pair (.name 1) (.name 0))))

example : (rangeBody true).onSmallerParts = true := by decide

example : (rangeBody false).onSmallerParts = false := by decide

example : (Raw.app (.define (rangeBody true) (rangeBody true)) (.pair (.lit 5) (.lit 2))).run 400 =
    .lit 0 := by decide

def upUntilBody : Raw :=
  .fn (.app
    (.block (.fn (.lit 0))
      (.fnPair (.app (.name 3) (.app (.op .intAdd) (.pair (.name 1) (.lit 1))))))
    (.app (.op .atLeast) (.pair (.name 0) (.lit 10))))

example : upUntilBody.onSmallerParts = true := by decide

example : (Raw.app (.define upUntilBody upUntilBody) (.lit 7)).run 400 = .lit 0 := by decide

def ackBody (inner : Raw) : Raw :=
  .fnPair (.app
    (.block (.fn (succ (.name 1)))
      (.fn (.app
        (.block (.fn (.app (.name 4) (.pair (.name 1) (succ zero))))
          (.fn (.app (.name 4) (.pair (.name 1) inner))))
        (.name 1))))
    (.name 1))

example : (ackBody (.app (.name 4) (.pair (.name 3) (.name 0)))).onSmallerParts = true := by
  decide

example : (ackBody (.app (.name 4) (.pair (succ (.name 3)) (.name 0)))).onSmallerParts = false := by
  decide

example : (Raw.app (.define (ackBody (.app (.name 4) (.pair (.name 3) (.name 0))))
    (ackBody (.app (.name 4) (.pair (.name 3) (.name 0))))) (.pair two one)).run 2000 =
    succ (succ (succ (succ (succ zero)))) := by decide

def deepBody : Raw :=
  .fnPair (.app
    (.fnPair (.app
      (.block (.fn (.name 3)) (.fn (.app (.name 5) (.pair (.pair (.name 2) (.name 0)) (.name 3)))))
      (.name 0)))
    (.name 1))

example : deepBody.onSmallerParts = true := by decide

example : World.answer ⟨[], [], []⟩ (.pair (.host .print true) (Raw.ofBytes [104, 105]))
    (.fn (.name 0)) = some (.app (.fn (.name 0)) .unit, ⟨[], [], [[104, 105]]⟩) := by decide

example : World.answer ⟨[], [], []⟩ (.pair (.host .print false) (Raw.ofText "€")) (.fn (.name 0)) =
    some (.fail, ⟨[], [], []⟩) := by decide

example : (Raw.pair (.pair (.host .print false) (Raw.ofBytes [104])) (.fn (.name 0))).step =
    some (.pair (.pair (.host .print true) (Raw.ofBytes [104]))
      (Raw.guarded .print (.name 0))) := by
  decide

example : (Raw.app (Raw.guarded .print (.name 0)) (.lit 5)).run 10 = .fail := by decide

example : (Raw.app (Raw.guarded .print (.name 0)) .unit).run 10 = .unit := by decide

example : (Raw.app (Raw.guarded .read (.name 0)) (Raw.ofBytes [1, 255])).run 200 =
    Raw.ofBytes [1, 255] := by decide

example : (Raw.app (Raw.guarded .read (.name 0)) (Raw.ofBytes [256])).run 200 = .fail := by
  decide

example :
    World.answer ⟨[], [("a", [120, 255])], []⟩ (.pair (.host .read false) (Raw.ofText "a"))
      (.fn (.name 0)) =
      some (.app (.fn (.name 0)) (Raw.ofBytes [120, 255]), ⟨[], [("a", [120, 255])], []⟩) := by
  decide

example : World.answer ⟨[], [], []⟩ (.pair (.host .read false) (Raw.ofText "a")) (.fn (.name 0)) =
    some (.fail, ⟨[], [], []⟩) := by decide

example : World.answer ⟨[], [], []⟩ (.pair (.host .print false) (.lit 5)) (.fn (.name 0)) =
    some (.fail, ⟨[], [], []⟩) := by decide

example : World.answer ⟨[], [], []⟩ .input (.fn (.name 0)) = none := by decide

example : Raw.serve 100 10 ⟨[3], [], []⟩ (ask (.app .first (.name 0))) =
    some (.app .first (.lit 3), ⟨[], [], []⟩) := by decide

example : Raw.serve 100 10 ⟨[], [], []⟩
    (.app .second (.pair
      (.pair (.host .write false) (.pair (Raw.ofText "a") (Raw.ofBytes [0, 200])))
      (.fn (.app .first (.name 0))))) =
    some (.app .first .unit, ⟨[], [("a", [0, 200])], []⟩) := by decide

example : World.answer ⟨[], [], []⟩
    (.pair (.host .write false) (.pair (Raw.ofText "a") (Raw.ofBytes [256]))) (.fn (.name 0)) =
    some (.fail, ⟨[], [], []⟩) := by decide

example : (Raw.app (.op .intDiv) (.pair (.lit (-7)) (.lit 2))).step = some (.lit (-4)) := by decide

example : (Raw.app (.op .intMod) (.pair (.lit (-7)) (.lit 2))).step = some (.lit 1) := by decide

example : (Raw.app (.op .intDiv) (.pair (.lit 7) (.lit 0))).step = some .fail := by decide

end Tests

end Core
