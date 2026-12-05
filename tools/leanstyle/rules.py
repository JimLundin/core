"""The checks, each a function from one file to the problems found in it.

Most are taken from the Mathlib style guide; `comment` and `sorry` are this
project's own rules.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Iterator
from dataclasses import dataclass

from .lexer import Masked, is_ident_char, mask

MAX_LINE = 100
OPENERS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
CLOSERS = set(OPENERS.values())


@dataclass(frozen=True)
class Problem:
    line: int
    col: int
    rule: str
    message: str


@dataclass(frozen=True)
class Source:
    text: str
    masked: Masked

    @classmethod
    def of(cls, text: str) -> Source:
        return cls(text, mask(text))

    @property
    def lines(self) -> list[str]:
        return self.text.split("\n")

    @property
    def code_lines(self) -> list[str]:
        return self.masked.code.split("\n")

    def position(self, offset: int) -> tuple[int, int]:
        line = self.text.count("\n", 0, offset) + 1
        return line, offset - (self.text.rfind("\n", 0, offset) + 1) + 1


Rule = Callable[[Source], Iterator[Problem]]


def words(code: str, word: str) -> Iterator[int]:
    for m in re.finditer(re.escape(word), code):
        start, end = m.start(), m.end()
        before = code[start - 1] if start else " "
        after = code[end] if end < len(code) else " "
        if not is_ident_char(before) and before != "." and not is_ident_char(after):
            yield start


def comment(src: Source) -> Iterator[Problem]:
    for start, _ in src.masked.comments:
        yield Problem(*src.position(start), "comment", "no comments, doc comments included")


def sorry(src: Source) -> Iterator[Problem]:
    for start in words(src.masked.code, "sorry"):
        yield Problem(*src.position(start), "sorry", "no `sorry`")


def line_length(src: Source) -> Iterator[Problem]:
    for n, line in enumerate(src.lines, 1):
        if len(line) > MAX_LINE:
            yield Problem(
                n, MAX_LINE + 1, "line-length", f"line is {len(line)} characters, over {MAX_LINE}"
            )


def whitespace(src: Source) -> Iterator[Problem]:
    for n, line in enumerate(src.lines, 1):
        if "\t" in line:
            yield Problem(n, line.index("\t") + 1, "whitespace", "tab")
        if "\r" in line:
            yield Problem(n, line.index("\r") + 1, "whitespace", "carriage return")
        stripped = line.rstrip(" \t\r")
        if stripped != line:
            yield Problem(n, len(stripped) + 1, "whitespace", "trailing whitespace")
    if not src.text.endswith("\n") or src.text.endswith("\n\n"):
        yield Problem(len(src.lines), 1, "whitespace", "the file must end in exactly one newline")


def fun_arrows(code: str) -> Iterator[int]:
    """Offsets of each `=>` that ends the binders of a `fun`."""
    for start in words(code, "fun"):
        i = start + 3
        while i < len(code) and code[i].isspace():
            i += 1
        if i < len(code) and code[i] == "|":
            continue
        depth = 0
        while i < len(code):
            c = code[i]
            if c in OPENERS:
                depth += 1
            elif c in CLOSERS:
                depth -= 1
                if depth < 0:
                    break
            elif depth == 0 and code.startswith("=>", i):
                yield i
                break
            elif depth == 0 and c == "↦":
                break
            i += 1


def fun_arrow(src: Source) -> Iterator[Problem]:
    for at in fun_arrows(src.masked.code):
        yield Problem(*src.position(at), "fun-arrow", "write `fun x ↦`, not `fun x =>`")
    for m in re.finditer("λ", src.masked.code):
        yield Problem(*src.position(m.start()), "fun-arrow", "write `fun`, not `λ`")


def dollar(src: Source) -> Iterator[Problem]:
    for m in re.finditer(r"(?<!\S)\$(?=\s)", src.masked.code):
        yield Problem(*src.position(m.start()), "dollar", "write `<|`, not `$`")


def cdot(src: Source) -> Iterator[Problem]:
    for n, line in enumerate(src.code_lines, 1):
        m = re.match(r"\s*\.\s", line)
        if m:
            yield Problem(n, m.end() - 1, "cdot", "focus with `·`, not `.`")


def line_start(src: Source) -> Iterator[Problem]:
    for n, line in enumerate(src.code_lines, 1):
        stripped = line.strip()
        if stripped == "by":
            yield Problem(
                n, line.index("by") + 1, "line-start", "put `by` at the end of the line before"
            )
        elif stripped.startswith(":="):
            yield Problem(
                n, line.index(":=") + 1, "line-start", "put `:=` at the end of the line before"
            )


SET_OPTION = re.compile(r"\bset_option\s+(pp\.|trace\.|profiler\b)")


def set_option(src: Source) -> Iterator[Problem]:
    for m in SET_OPTION.finditer(src.masked.code):
        yield Problem(
            *src.position(m.start()), "set-option", "no debugging options left in the source"
        )


TYPE_DECL = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:inductive|structure|class)\s+(\S+)",
    re.M,
)


def type_name(src: Source) -> Iterator[Problem]:
    for m in TYPE_DECL.finditer(src.masked.code):
        name = m.group(1).rsplit(".", 1)[-1]
        if not name[0].isupper() or "_" in name:
            yield Problem(
                *src.position(m.start(1)), "type-name", f"type `{name}` should be UpperCamelCase"
            )


RULES: list[Rule] = [
    comment,
    sorry,
    line_length,
    whitespace,
    fun_arrow,
    dollar,
    cdot,
    line_start,
    set_option,
    type_name,
]


def check(text: str) -> list[Problem]:
    src = Source.of(text)
    return sorted((p for rule in RULES for p in rule(src)), key=lambda p: (p.line, p.col))


def fix(text: str) -> str:
    """Rewrite what can be rewritten without judgement: `fun x =>` and whitespace."""
    code = mask(text).code
    chars = list(text)
    for at in reversed(list(fun_arrows(code))):
        chars[at : at + 2] = ["↦"]
    lines = "".join(chars).split("\n")
    return "\n".join(line.rstrip(" \t\r") for line in lines).rstrip("\n") + "\n"
