import re
from dataclasses import dataclass
from itertools import accumulate, chain, compress, pairwise

from ordered.types import FrozenList

TOKEN = re.compile(
    r"""
    (?P<line>--[^\n]*)
    | (?P<block>/-)
    | (?<![\w'!?])r(?P<hashes>\#*)"(?s:.)*?"(?P=hashes)
    | "(?:\\(?s:.)|[^"\\])*"?
    | (?<![\w'!?₀-ₜ])'(?:\\[^'\n]*|[^'\\\n])'
    """,
    re.VERBOSE,
)
BLOCK_EDGE = re.compile(r"/-|-/")
OPENER = "/-"
CLOSED = -1


@dataclass(frozen=True, slots=True)
class Span:
    start: int
    end: int
    comment: bool


@dataclass(frozen=True, slots=True)
class Masked:
    code: str
    comments: FrozenList[Span]


def block_end(text: str, start: int) -> int:
    edges = FrozenList(BLOCK_EDGE.finditer(text, start + len(OPENER)))
    steps = (1 if edge.group() == OPENER else -1 for edge in edges)
    closed = (depth == CLOSED for depth in accumulate(steps))
    return next(compress((edge.end() for edge in edges), closed), len(text))


def span_of(text: str, token: re.Match[str]) -> Span:
    if token.group("block"):
        return Span(token.start(), block_end(text, token.start()), comment=True)
    return Span(token.start(), token.end(), comment=bool(token.group("line")))


def spans(text: str) -> FrozenList[Span]:
    found: list[Span] = []
    position = 0
    for _ in text:
        token = TOKEN.search(text, position)
        if token is None:
            break
        span = span_of(text, token)
        found.append(span)
        position = span.end
    return FrozenList(found)


def blank(text: str) -> str:
    return re.sub(r"[^\n]", " ", text)


def mask(text: str) -> Masked:
    found = spans(text)
    edges = chain.from_iterable((span.start, span.end) for span in found)
    bounds = pairwise((0, *edges, len(text)))
    pieces = (
        blank(text[start:end]) if index % 2 else text[start:end]
        for index, (start, end) in enumerate(bounds)
    )
    comments = FrozenList(span for span in found if span.comment)
    return Masked("".join(pieces), comments)
