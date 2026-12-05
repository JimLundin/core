import re
lazy from collections.abc import Sequence

from ordered.types import FrozenList

from leanstyle.core.rules import Problem

IMPORT = re.compile(r"^import\s+(?P<module>\S+)", re.MULTILINE)


def missing_imports(
    root: str, text: str, modules: Sequence[str]
) -> FrozenList[Problem]:
    imported = FrozenList(
        match.group("module") for match in IMPORT.finditer(text)
    )
    return FrozenList(
        Problem(1, 1, "root-imports", f"`{root}` does not import `{module}`")
        for module in sorted(modules)
        if module not in imported
    )
