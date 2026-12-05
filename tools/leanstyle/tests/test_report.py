from ordered.types import FrozenList

from leanstyle.core.arguments import Arguments, parse
from leanstyle.core.report import exit_code, lines_of, report
from leanstyle.core.revision import Revision, revise
from leanstyle.core.rules import Problem


def test_lines_and_report() -> None:
    lines = lines_of("A.lean", [Problem(3, 7, "sorry", "no `sorry`")])
    assert lines == ("A.lean:3:7: sorry: no `sorry`",)
    assert report(lines) == "A.lean:3:7: sorry: no `sorry`\n"
    assert not report([])


def test_exit_code() -> None:
    assert exit_code(["a"]) == 1
    assert exit_code([]) == 0


def test_parse() -> None:
    assert parse(["a", "b"]) == Arguments(FrozenList(("a", "b")), fix=False)
    assert parse(["--fix", "a"]) == Arguments(FrozenList(("a",)), fix=True)
    assert parse([]) is None
    assert parse(["--fix"]) is None
    assert parse(["--other", "a"]) is None


def test_revise() -> None:
    assert revise("x ", rewrite=False) == Revision("x ", changed=False)
    assert revise("x ", rewrite=True) == Revision("x\n", changed=True)
    assert revise("x\n", rewrite=True) == Revision("x\n", changed=False)
