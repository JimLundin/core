"""Split Lean source into code, string literals and comments.

The checks only need to know which characters are code. `mask` returns the
source with every character inside a string, character literal or comment
replaced by a space (newlines are kept), so offsets and line numbers still
match the original text, and the spans of the comments it removed.
"""

from __future__ import annotations

from dataclasses import dataclass

IDENT_PUNCT = "_'!?"


def is_ident_char(c: str) -> bool:
    return c.isalnum() or c in IDENT_PUNCT or "₀" <= c <= "ₜ"


@dataclass(frozen=True)
class Masked:
    code: str
    comments: list[tuple[int, int]]


def mask(src: str) -> Masked:
    out = list(src)
    comments: list[tuple[int, int]] = []
    i, n = 0, len(src)

    def blank(start: int, end: int) -> None:
        for k in range(start, end):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        c = src[i]
        if src.startswith("--", i):
            end = src.find("\n", i)
            end = n if end == -1 else end
            comments.append((i, end))
            blank(i, end)
            i = end
        elif src.startswith("/-", i):
            end = _block_comment_end(src, i)
            comments.append((i, end))
            blank(i, end)
            i = end
        elif c == "r" and _raw_string_start(src, i):
            end = _raw_string_end(src, i)
            blank(i + 1, end)
            i = end
        elif c == '"':
            end = _string_end(src, i)
            blank(i + 1, end - 1)
            i = end
        elif c == "'" and (i == 0 or not is_ident_char(src[i - 1])):
            end = _char_end(src, i)
            blank(i + 1, end - 1)
            i = end
        else:
            i += 1
    return Masked("".join(out), comments)


def _block_comment_end(src: str, i: int) -> int:
    depth, i, n = 0, i, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif src.startswith("-/", i):
            depth -= 1
            i += 2
            if depth == 0:
                return i
        else:
            i += 1
    return n


def _string_end(src: str, i: int) -> int:
    i, n = i + 1, len(src)
    while i < n:
        if src[i] == "\\":
            i += 2
        elif src[i] == '"':
            return i + 1
        else:
            i += 1
    return n


def _char_end(src: str, i: int) -> int:
    j = i + 1
    if j < len(src) and src[j] == "\\":
        close = src.find("'", j + 2)
    else:
        close = j + 1 if j + 1 < len(src) and src[j + 1] == "'" else -1
    return i + 1 if close == -1 else close + 1


def _raw_string_start(src: str, i: int) -> bool:
    if i > 0 and is_ident_char(src[i - 1]):
        return False
    j = i + 1
    while j < len(src) and src[j] == "#":
        j += 1
    return j < len(src) and src[j] == '"'


def _raw_string_end(src: str, i: int) -> int:
    j = i + 1
    while src[j] == "#":
        j += 1
    close = '"' + "#" * (j - i - 1)
    end = src.find(close, j + 1)
    return len(src) if end == -1 else end + len(close)
