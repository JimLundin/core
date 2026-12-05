from ordered.types import FrozenList

from leanstyle.core.layout import Layout, Library, layout


def test_layout_finds_sources_and_libraries() -> None:
    paths = [
        "lakefile.toml",
        "Core.lean",
        "Core/B.lean",
        "Core/A/C.lean",
        "Main.lean",
        "Notes.md",
        ".lake/packages/x/X.lean",
        "inner/lakefile.toml",
        "inner/Inner.lean",
        "Loose/D.lean",
    ]
    assert layout(paths) == Layout(
        sources=FrozenList((
            "Core.lean",
            "Core/A/C.lean",
            "Core/B.lean",
            "Loose/D.lean",
            "Main.lean",
        )),
        libraries=FrozenList((
            Library("Core.lean", "Core", FrozenList(("Core.A.C", "Core.B"))),
        )),
    )
