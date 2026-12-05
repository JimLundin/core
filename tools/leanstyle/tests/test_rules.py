import pytest
from hypothesis import given
from hypothesis import strategies as st

from leanstyle.core.rules import MAX_LINE, Problem, check, fix, fun_arrows


def rules(text: str) -> list[str]:
    return [found.rule for found in check(text)]


def test_clean_file_has_no_problems() -> None:
    assert check("theorem t : 1 = 1 := by\n  rfl\n") == ()


@pytest.mark.parametrize(
    "text", ["-- a\n", "/-- a -/\ndef x := 1\n", "/-! a -/\n"]
)
def test_every_comment_is_a_problem(text: str) -> None:
    assert check(text) == (
        Problem(1, 1, "comment", "no comments, doc comments included"),
    )


def test_sorry_in_code_but_not_in_a_string() -> None:
    assert check("theorem t : False := sorry\n") == (
        Problem(1, 22, "sorry", "no `sorry`"),
    )
    assert rules('def s := "sorry"\n') == []
    assert rules("def sorryNot := 1\n") == []


def test_line_length_counts_characters() -> None:
    fits = "def x := " + "↦" * (MAX_LINE - 9) + "\n"
    over = "def x := " + "a" * (MAX_LINE - 8) + "\n"
    assert rules(fits) == []
    assert check(over) == (
        Problem(
            1,
            MAX_LINE + 1,
            "line-length",
            f"line is {MAX_LINE + 1} characters, over {MAX_LINE}",
        ),
    )


def test_whitespace() -> None:
    assert check("def x := 1 \n") == (
        Problem(1, 11, "whitespace", "trailing whitespace"),
    )
    assert check("def\tx := 1\n") == (
        Problem(1, 4, "whitespace", "tab or carriage return"),
    )
    ending = "the file must end in exactly one newline"
    assert check("def x := 1") == (Problem(1, 11, "whitespace", ending),)
    assert check("def x := 1\n\n") == (Problem(3, 1, "whitespace", ending),)


def test_fun_arrow() -> None:
    assert check("def f := fun (x : Nat) => x\n") == (
        Problem(1, 24, "fun-arrow", "write `fun x ↦`, not `fun x =>`"),
    )
    assert rules("def f := fun x ↦ match x with | 0 => 1 | _ => 2\n") == []
    assert rules("def f : Nat → Nat := fun | 0 => 1 | _ => 2\n") == []
    assert rules("def f := (g fun) => x\n") == []
    assert check("def f := λ x ↦ x\n") == (
        Problem(1, 10, "fun-arrow", "write `fun`, not `λ`"),
    )


def test_fun_arrows_finds_only_binder_arrows() -> None:
    code = "fun ⟨a, b⟩ => fun c => (fun d => d) ; fun e ↦ x => y ; fun"
    assert fun_arrows(code) == (11, 20, 30)


def test_dollar_cdot_and_line_start() -> None:
    assert check("def x := f $ g\n") == (
        Problem(1, 12, "dollar", "write `<|`, not `$`"),
    )
    assert check("example : True := by\n  . trivial\n") == (
        Problem(2, 3, "cdot", "focus with `·`, not `.`"),
    )
    assert rules("example : True :=\n  by trivial\n") == []
    assert check("example : True :=\n  by\n  trivial\n") == (
        Problem(2, 4, "line-start", "put `by` at the end of the line before"),
    )
    leading = "put an operator or `:=` at the end of the line before"
    assert check("def x : Nat\n  := 1\n") == (
        Problem(2, 4, "line-start", leading),
    )
    assert check("example : a\n    = b := rfl\n") == (
        Problem(2, 5, "line-start", leading),
    )
    assert rules("def f := match x with\n  | 0 => 1\n") == []


def test_set_option() -> None:
    assert check("set_option pp.all true\n") == (
        Problem(1, 1, "set-option", "no debugging options left in the source"),
    )
    assert rules("set_option maxHeartbeats 400000\n") == []


def test_type_and_theorem_names() -> None:
    assert check("inductive my_type where\n") == (
        Problem(1, 11, "type-name", "type `my_type` should be UpperCamelCase"),
    )
    assert rules("structure Core.MyType where\n") == []
    assert check("theorem S_D : True := trivial\n") == (
        Problem(1, 9, "theorem-name", "theorem `S_D` should be snake_case"),
    )
    assert rules("@[simp] theorem W.fold_unique : True := trivial\n") == []
    assert rules("theorem den_app_fnSum_left : True := trivial\n") == []


def test_problems_are_in_order() -> None:
    found = check("def x := f $ g -- c\n")
    assert [(p.line, p.column) for p in found] == [(1, 12), (1, 16)]


def test_fix_rewrites_arrows_and_whitespace() -> None:
    before = "def f := fun x => match x with\n  | 0 => 1  \n  | _ => 2\n\n"
    after = "def f := fun x ↦ match x with\n  | 0 => 1\n  | _ => 2\n"
    assert fix(before) == after
    assert check(after) == ()


@given(st.text(alphabet="fun x=>↦ \n(|)", max_size=40))
def test_fix_is_idempotent(text: str) -> None:
    assert fix(fix(text)) == fix(text)


def test_positions_after_a_leading_newline() -> None:
    assert check("\n$ x\n") == (Problem(2, 1, "dollar", "write `<|`, not `$`"),)


def test_fix_keeps_other_trailing_characters() -> None:
    assert fix("x\f") == "x\f\n"
    assert fix("fun X") == "fun X\n"
    assert fix("fun a => b => c\n") == "fun a \u21a6 b => c\n"


def test_fun_arrow_inside_brackets() -> None:
    assert fun_arrows("(fun x => y)") == (7,)
    assert fun_arrows("fun (x => y) => z") == (13,)
    assert fun_arrows("fun x") == ()
