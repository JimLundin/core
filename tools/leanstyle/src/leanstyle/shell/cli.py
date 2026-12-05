import sys
from pathlib import Path

from ordered.types import FrozenList

from leanstyle.core.arguments import USAGE, parse
from leanstyle.core.imports import missing_imports
from leanstyle.core.layout import Library, layout
from leanstyle.core.report import exit_code, lines_of, report
from leanstyle.core.revision import revise
from leanstyle.core.rules import check
from leanstyle.shell.files import listing

ENCODING = "utf-8"


def review(path: Path, *, rewrite: bool) -> FrozenList[str]:
    revision = revise(path.read_text(encoding=ENCODING), rewrite=rewrite)
    if revision.changed:
        _ = path.write_text(revision.text, encoding=ENCODING)
    return lines_of(str(path), check(revision.text))


def review_root(package: Path, library: Library) -> FrozenList[str]:
    root = package / library.root
    text = root.read_text(encoding=ENCODING)
    return lines_of(
        str(root), missing_imports(library.name, text, library.modules)
    )


def review_package(package: Path, *, rewrite: bool) -> FrozenList[str]:
    found = layout(listing(package))
    sources = (
        line
        for source in found.sources
        for line in review(package / source, rewrite=rewrite)
    )
    roots = (
        line
        for library in found.libraries
        for line in review_root(package, library)
    )
    return FrozenList((*sources, *roots))


def main() -> int:
    _, *given = sys.argv
    arguments = parse(given)
    if arguments is None:
        _ = sys.stderr.write(USAGE)
        return 2
    lines = FrozenList(
        line
        for package in arguments.packages
        for line in review_package(Path(package), rewrite=arguments.fix)
    )
    _ = sys.stdout.write(report(lines))
    return exit_code(lines)
