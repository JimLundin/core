import re
from dataclasses import dataclass
from itertools import accumulate, chain, pairwise

from ordered.types import FrozenList

from leanstyle.core.lexer import mask

MAX_LINE = 100
OPENERS = "([{\u27e8\u2983"
CLOSERS = ")]}\u27e9\u2984"
MAPSTO = "\u21a6"
ARROW = "=>"
IDENTIFIER = r"[\w'!?\u2080-\u209c]"
FUN = re.compile(rf"(?<![\w'!?.\u2080-\u209c])fun(?!{IDENTIFIER})\s*")
DOLLAR = re.compile(r"(?<!\S)\$(?=\s)")
CDOT = re.compile(r"^[ \t]*\.(?=\s)", re.MULTILINE)
SORRY = re.compile(rf"(?<![\w'!?.\u2080-\u209c])sorry(?!{IDENTIFIER})")
LAMBDA = re.compile(r"\u03bb")
LONE_BY = re.compile(r"^[ \t]*by[ \t]*$", re.MULTILINE)
LEADING = re.compile(
    r"""
    ^[ \t]*
    (?: := | =(?!>) | \u2194 | \u2227 | \u2228 | \u2192 | \u2260 | \u2264
      | \u2265 | \u2218 | \+\+ | [+*\-](?=\s) )
    """,
    re.MULTILINE | re.VERBOSE,
)
DEBUG_OPTION = re.compile(r"\bset_option\s+(?:pp\.|trace\.|profiler\b)")
TYPE_DECLARATION = re.compile(
    r"""
    ^[ \t]* (?:(?:private|protected|noncomputable|unsafe)\s+)*
    (?:inductive|structure|class) \s+ (?P<name>[^\s(:{\[]+)
    """,
    re.MULTILINE | re.VERBOSE,
)
THEOREM = re.compile(
    r"""
    ^[ \t]* (?:@\[[^\]]*\]\s*)? (?:(?:private|protected)\s+)*
    theorem \s+ (?P<name>[^\s(:{\[]+)
    """,
    re.MULTILINE | re.VERBOSE,
)
UPPER_CAMEL = re.compile(r"[A-Z][^_]*")
UPPER_SEGMENT = re.compile(r"(?:^|_)[A-Z]")
TRAILING = re.compile(r"[ \t\r]+$", re.MULTILINE)
TAB = re.compile(r"[\t\r]")


@dataclass(frozen=True, slots=True)
class Problem:
    line: int
    column: int
    rule: str
    message: str


@dataclass(frozen=True, slots=True)
class Source:
    text: str
    code: str
    comments: FrozenList[int]


def source_of(text: str) -> Source:
    masked = mask(text)
    starts = FrozenList(span.start for span in masked.comments)
    return Source(text, masked.code, starts)


def problem(text: str, offset: int, rule: str, message: str) -> Problem:
    before = text[:offset]
    line_start = before.rfind("\n") + 1
    return Problem(
        before.count("\n") + 1, offset - line_start + 1, rule, message
    )


def comment(source: Source) -> FrozenList[Problem]:
    message = "no comments, doc comments included"
    return FrozenList(
        problem(source.text, start, "comment", message)
        for start in source.comments
    )


def sorry(source: Source) -> FrozenList[Problem]:
    return FrozenList(
        problem(source.text, found.start(), "sorry", "no `sorry`")
        for found in SORRY.finditer(source.code)
    )


def line_length(source: Source) -> FrozenList[Problem]:
    return FrozenList(
        Problem(
            number,
            MAX_LINE + 1,
            "line-length",
            f"line is {len(line)} characters, over {MAX_LINE}",
        )
        for number, line in enumerate(source.text.split("\n"), 1)
        if len(line) > MAX_LINE
    )


def whitespace(source: Source) -> FrozenList[Problem]:
    found = [
        problem(
            source.text, match.start(), "whitespace", "tab or carriage return"
        )
        for match in TAB.finditer(source.text)
    ]
    found.extend(
        problem(source.text, match.start(), "whitespace", "trailing whitespace")
        for match in TRAILING.finditer(source.text)
    )
    ending = source.text.endswith("\n") and not source.text.endswith("\n\n")
    if not ending:
        message = "the file must end in exactly one newline"
        found.append(
            problem(source.text, len(source.text), "whitespace", message)
        )
    return FrozenList(found)


def stopping(code: str, offset: int, depth: int) -> bool:
    ends_binders = code.startswith(MAPSTO, offset) or code.startswith(
        ARROW, offset
    )
    return depth < 0 or (depth == 0 and ends_binders)


def arrow_after(code: str, start: int) -> int | None:
    depths = accumulate(
        (character in OPENERS) - (character in CLOSERS)
        for character in code[start:]
    )
    stops = (
        offset
        for offset, depth in enumerate(depths, start)
        if stopping(code, offset, depth)
    )
    end = next(stops, None)
    return end if end is not None and code.startswith(ARROW, end) else None


def fun_arrows(code: str) -> FrozenList[int]:
    found = (
        arrow_after(code, match.end())
        for match in FUN.finditer(code)
        if not code.startswith("|", match.end())
    )
    return FrozenList(arrow for arrow in found if arrow is not None)


def fun_arrow(source: Source) -> FrozenList[Problem]:
    arrows = (
        problem(source.text, at, "fun-arrow", "write `fun x ↦`, not `fun x =>`")
        for at in fun_arrows(source.code)
    )
    lambdas = (
        problem(source.text, match.start(), "fun-arrow", "write `fun`, not `λ`")
        for match in LAMBDA.finditer(source.code)
    )
    return FrozenList((*arrows, *lambdas))


def matches(
    source: Source, pattern: re.Pattern[str], rule: str, message: str
) -> FrozenList[Problem]:
    return FrozenList(
        problem(source.text, match.end() - 1, rule, message)
        for match in pattern.finditer(source.code)
    )


def dollar(source: Source) -> FrozenList[Problem]:
    return matches(source, DOLLAR, "dollar", "write `<|`, not `$`")


def cdot(source: Source) -> FrozenList[Problem]:
    return matches(source, CDOT, "cdot", "focus with `·`, not `.`")


def line_start(source: Source) -> FrozenList[Problem]:
    lone_by = matches(
        source, LONE_BY, "line-start", "put `by` at the end of the line before"
    )
    leading = matches(
        source,
        LEADING,
        "line-start",
        "put an operator or `:=` at the end of the line before",
    )
    return FrozenList((*lone_by, *leading))


def set_option(source: Source) -> FrozenList[Problem]:
    message = "no debugging options left in the source"
    return FrozenList(
        problem(source.text, match.start(), "set-option", message)
        for match in DEBUG_OPTION.finditer(source.code)
    )


def last_component(name: str) -> str:
    _, _, last = name.rpartition(".")
    return last


def type_name(source: Source) -> FrozenList[Problem]:
    return FrozenList(
        problem(
            source.text,
            match.start("name"),
            "type-name",
            f"type `{name}` should be UpperCamelCase",
        )
        for match in TYPE_DECLARATION.finditer(source.code)
        if not UPPER_CAMEL.fullmatch(
            name := last_component(match.group("name"))
        )
    )


def theorem_name(source: Source) -> FrozenList[Problem]:
    return FrozenList(
        problem(
            source.text,
            match.start("name"),
            "theorem-name",
            f"theorem `{name}` should be snake_case",
        )
        for match in THEOREM.finditer(source.code)
        if UPPER_SEGMENT.search(name := last_component(match.group("name")))
    )


def check(text: str) -> FrozenList[Problem]:
    source = source_of(text)
    found = (
        *comment(source),
        *sorry(source),
        *line_length(source),
        *whitespace(source),
        *fun_arrow(source),
        *dollar(source),
        *cdot(source),
        *line_start(source),
        *set_option(source),
        *type_name(source),
        *theorem_name(source),
    )
    return FrozenList(
        sorted(found, key=lambda found: (found.line, found.column))
    )


def with_arrows(text: str) -> str:
    arrows = fun_arrows(mask(text).code)
    edges = chain.from_iterable((arrow, arrow + len(ARROW)) for arrow in arrows)
    bounds = pairwise((0, *edges, len(text)))
    return "".join(
        MAPSTO if index % 2 else text[start:end]
        for index, (start, end) in enumerate(bounds)
    )


def fix(text: str) -> str:
    return TRAILING.sub("", with_arrows(text)).rstrip("\n") + "\n"
