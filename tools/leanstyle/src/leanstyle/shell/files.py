lazy from pathlib import Path

from ordered.types import FrozenList


def listing(package: Path) -> FrozenList[str]:
    return FrozenList(
        path.relative_to(package).as_posix()
        for path in package.rglob("*")
        if path.is_file()
    )
