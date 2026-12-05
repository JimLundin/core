from dataclasses import dataclass
lazy from collections.abc import Sequence

from ordered.types import FrozenList

FIX = "--fix"
USAGE = "usage: leanstyle [--fix] PACKAGE...\n"


@dataclass(frozen=True, slots=True)
class Arguments:
    packages: FrozenList[str]
    fix: bool


def parse(given: Sequence[str]) -> Arguments | None:
    flags = FrozenList(word for word in given if word.startswith("-"))
    packages = FrozenList(word for word in given if not word.startswith("-"))
    if not packages or any(flag != FIX for flag in flags):
        return None
    return Arguments(packages, fix=FIX in flags)
