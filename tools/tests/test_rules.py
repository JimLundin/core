import unittest

from leanstyle.lexer import mask
from leanstyle.rules import check, fix


def rules(text: str) -> list[str]:
    return [p.rule for p in check(text)]


class Lexer(unittest.TestCase):
    def test_strings_and_chars_are_not_code(self):
        code = mask('def a := "-- x" ++ \'"\' ++ "/-"\n').code
        self.assertNotIn("--", code)
        self.assertNotIn("/-", code)

    def test_primes_are_not_char_literals(self):
        self.assertEqual(rules("def f (a' b' : Nat) := a' -- c\n"), ["comment"])

    def test_nested_block_comment(self):
        self.assertEqual(mask("/- a /- b -/ c -/ x\n").code.strip(), "x")


class Rules(unittest.TestCase):
    def test_clean(self):
        self.assertEqual(rules("theorem t : 1 = 1 := by\n  rfl\n"), [])

    def test_comments(self):
        for text in ["-- a\n", "/-- a -/\ndef x := 1\n", "/-! a -/\n"]:
            self.assertEqual(rules(text), ["comment"], text)

    def test_sorry(self):
        self.assertEqual(rules("theorem t : False := sorry\n"), ["sorry"])
        self.assertEqual(rules('def s := "sorry"\n'), [])

    def test_line_length_counts_characters(self):
        self.assertEqual(rules("def x := " + "↦" * 91 + "\n"), [])
        self.assertEqual(rules("def x := " + "a" * 92 + "\n"), ["line-length"])

    def test_whitespace(self):
        self.assertEqual(rules("def x := 1 \n"), ["whitespace"])
        self.assertEqual(rules("def x := 1"), ["whitespace"])
        self.assertEqual(rules("def x := 1\n\n"), ["whitespace"])

    def test_fun_arrow(self):
        self.assertEqual(rules("def f := fun (x : Nat) => x\n"), ["fun-arrow"])
        self.assertEqual(rules("def f := fun x ↦ match x with | 0 => 1 | _ => 2\n"), [])
        self.assertEqual(rules("def f : Nat → Nat := fun | 0 => 1 | _ => 2\n"), [])
        self.assertEqual(rules("def f := λ x ↦ x\n"), ["fun-arrow"])

    def test_dollar_cdot_line_start(self):
        self.assertEqual(rules("def x := f $ g\n"), ["dollar"])
        self.assertEqual(rules("theorem t : True := by\n  . trivial\n"), ["cdot"])
        self.assertEqual(rules("theorem t : True :=\n  by trivial\n"), [])
        self.assertEqual(rules("theorem t : True :=\n  by\n  trivial\n"), ["line-start"])
        self.assertEqual(rules("def x : Nat\n  := 1\n"), ["line-start"])

    def test_set_option_and_type_name(self):
        self.assertEqual(rules("set_option pp.all true\n"), ["set-option"])
        self.assertEqual(rules("set_option maxHeartbeats 400000\n"), [])
        self.assertEqual(rules("inductive my_type where\n"), ["type-name"])


class Fix(unittest.TestCase):
    def test_fix(self):
        before = "def f := fun x => match x with\n  | 0 => 1  \n  | _ => 2\n\n"
        after = "def f := fun x ↦ match x with\n  | 0 => 1\n  | _ => 2\n"
        self.assertEqual(fix(before), after)
        self.assertEqual(check(after), [])


if __name__ == "__main__":
    unittest.main()
