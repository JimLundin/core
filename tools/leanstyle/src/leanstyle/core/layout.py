from dataclasses import dataclass
from pathlib import PurePosixPath
lazy from collections.abc import Sequence

from ordered.types import FrozenList, FrozenOrderedSet

LAKEFILES = FrozenOrderedSet(("lakefile.toml", "lakefile.lean"))
LEAN = ".lean"


@dataclass(frozen=True, slots=True)
class Library:
    root: str
    name: str
    modules: FrozenList[str]


@dataclass(frozen=True, slots=True)
class Layout:
    sources: FrozenList[str]
    libraries: FrozenList[Library]


def hidden(path: PurePosixPath) -> bool:
    return any(part.startswith(".") for part in path.parts)


def nested(
    path: PurePosixPath, packages: FrozenOrderedSet[PurePosixPath]
) -> bool:
    return any(parent in packages for parent in path.parents)


def module_of(path: PurePosixPath) -> str:
    return ".".join(path.with_suffix("").parts)


def library_of(
    root: PurePosixPath, sources: Sequence[PurePosixPath]
) -> Library:
    folder = root.with_suffix("")
    modules = FrozenList(
        module_of(source) for source in sources if folder in source.parents
    )
    return Library(str(root), folder.name, modules)


def layout(paths: Sequence[str]) -> Layout:
    files = FrozenList(PurePosixPath(path) for path in sorted(paths))
    packages = FrozenOrderedSet(
        file.parent
        for file in files
        if file.name in LAKEFILES and file.parent != PurePosixPath()
    )
    sources = FrozenList(
        file
        for file in files
        if file.suffix == LEAN
        and not hidden(file)
        and not nested(file, packages)
    )
    folders = FrozenOrderedSet(source.parent for source in sources)
    libraries = FrozenList(
        library_of(source, sources)
        for source in sources
        if source.parent == PurePosixPath()
        and source.with_suffix("") in folders
    )
    return Layout(FrozenList(str(source) for source in sources), libraries)
