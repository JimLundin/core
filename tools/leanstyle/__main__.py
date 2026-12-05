"""Check the Lean packages given on the command line.

    python -m leanstyle lean lean/model
    python -m leanstyle --fix lean lean/model

Each argument is a Lake package directory. A directory below it that holds its
own lakefile is a separate package and is left to its own argument.
"""

from __future__ import annotations

import argparse
import sys
import tomllib
from collections.abc import Iterator
from pathlib import Path

from .rules import Problem, check, fix

LAKEFILES = ("lakefile.toml", "lakefile.lean")


def sources(package: Path) -> Iterator[Path]:
    for path in sorted(package.iterdir()):
        if path.name.startswith("."):
            continue
        if path.is_dir():
            if not any((path / name).exists() for name in LAKEFILES):
                yield from sources(path)
        elif path.suffix == ".lean":
            yield path


def root_imports(package: Path) -> Iterator[tuple[Path, Problem]]:
    """Each library's root module imports every module of the library."""
    config = tomllib.loads((package / "lakefile.toml").read_text())
    for lib in config.get("lean_lib", []):
        name = lib["name"]
        root = package / f"{name}.lean"
        modules = {
            ".".join(p.relative_to(package).with_suffix("").parts) for p in sources(package / name)
        }
        imported = {
            line.removeprefix("import ").strip()
            for line in root.read_text().splitlines()
            if line.startswith("import ")
        }
        for module in sorted(modules - imported):
            yield root, Problem(1, 1, "root-imports", f"`{name}` does not import `{module}`")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="leanstyle", description=__doc__.split("\n")[0])
    parser.add_argument("packages", nargs="+", type=Path)
    parser.add_argument("--fix", action="store_true", help="rewrite what can be rewritten")
    args = parser.parse_args(argv)

    found: list[tuple[Path, Problem]] = []
    for package in args.packages:
        for path in sources(package):
            text = path.read_text(encoding="utf-8")
            if args.fix:
                fixed = fix(text)
                if fixed != text:
                    path.write_text(fixed, encoding="utf-8")
                    text = fixed
            found.extend((path, p) for p in check(text))
        found.extend(root_imports(package))

    for path, p in found:
        print(f"{path}:{p.line}:{p.col}: {p.rule}: {p.message}")
    if found:
        print(f"{len(found)} problem(s)", file=sys.stderr)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
