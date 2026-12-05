lazy from collections.abc import Sequence

from ordered.types import FrozenList

lazy from leanstyle.core.rules import Problem


def lines_of(path: str, found: Sequence[Problem]) -> FrozenList[str]:
    return FrozenList(
        f"{path}:{each.line}:{each.column}: {each.rule}: {each.message}"
        for each in found
    )


def report(lines: Sequence[str]) -> str:
    return "".join(f"{line}\n" for line in lines)


def exit_code(lines: Sequence[str]) -> int:
    return 1 if lines else 0
