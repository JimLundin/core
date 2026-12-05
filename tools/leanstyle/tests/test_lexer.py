from hypothesis import given
from hypothesis import strategies as st

from leanstyle.core.lexer import Span, block_end, mask, spans

LEAN_TEXT = st.text(alphabet="ab -/\"'\\r#\n{}x", max_size=40)


def test_line_comment_is_masked_and_recorded() -> None:
    masked = mask("def a := 1 -- note\ndef b := 2\n")
    assert masked.code == "def a := 1        \ndef b := 2\n"
    assert masked.comments == (Span(11, 18, comment=True),)


def test_nested_block_comment_ends_at_its_own_close() -> None:
    text = "/- a /- b -/ c -/ x"
    assert block_end(text, 0) == len(text) - 2
    assert mask(text).code.strip() == "x"


def test_unclosed_block_comment_runs_to_the_end() -> None:
    assert block_end("/- a /- b -/", 0) == len("/- a /- b -/")


def test_strings_and_characters_are_not_code() -> None:
    masked = mask("""def a := "-- x" ++ '"' ++ "/-" ++ '\\n'\n""")
    assert "--" not in masked.code
    assert "/-" not in masked.code
    assert masked.comments == ()


def test_escaped_quote_stays_inside_the_string() -> None:
    assert mask('"a\\"-- b" c').code == "          c"


def test_raw_string_is_not_code() -> None:
    assert mask('r#"-- "# x').code == "         x"


def test_primes_are_not_character_literals() -> None:
    masked = mask("def f (a' b' : Nat) := a' -- c\n")
    assert masked.code.startswith("def f (a' b' : Nat) := a'")
    assert masked.comments == (Span(26, 30, comment=True),)


def test_spans_mark_only_comments_as_comments() -> None:
    found = spans('"s" -- c')
    assert found == (Span(0, 3, comment=False), Span(4, 8, comment=True))


@given(LEAN_TEXT)
def test_mask_keeps_length_and_newlines(text: str) -> None:
    code = mask(text).code
    assert len(code) == len(text)
    assert [i for i, c in enumerate(code) if c == "\n"] == [
        i for i, c in enumerate(text) if c == "\n"
    ]


def test_block_end_counts_from_its_start() -> None:
    text = '"/-" /- a /- b -/ -/ c'
    assert block_end(text, 5) == len(text) - 2


def test_spans_follow_one_another() -> None:
    found = spans('"a" /- "b" -/ "c"')
    assert found == (
        Span(0, 3, comment=False),
        Span(4, 13, comment=True),
        Span(14, 17, comment=False),
    )


def test_mask_keeps_code_between_spans() -> None:
    assert mask('ab "c" d -- e\nf').code == "ab     d     \nf"
