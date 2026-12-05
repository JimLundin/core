import sys
lazy from pathlib import Path

lazy import pytest

from leanstyle.shell.cli import main


def package(root: Path) -> Path:
    _ = (root / "lakefile.toml").write_text('name = "p"\n')
    (root / "P").mkdir()
    _ = (root / "P.lean").write_text("import P.A\n")
    _ = (root / "P" / "A.lean").write_text("def f := fun x => x \n")
    _ = (root / "P" / "B.lean").write_text("def g := 1\n")
    return root


def run(monkeypatch: pytest.MonkeyPatch, *given: str) -> int:
    monkeypatch.setattr(sys, "argv", ["leanstyle", *given])
    return main()


def test_reports_problems(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    root = package(tmp_path)
    assert run(monkeypatch, str(root)) == 1
    assert capsys.readouterr().out == (
        f"{root}/P/A.lean:1:16: fun-arrow: write `fun x ↦`, not `fun x =>`\n"
        f"{root}/P/A.lean:1:20: whitespace: trailing whitespace\n"
        f"{root}/P.lean:1:1: root-imports: `P` does not import `P.B`\n"
    )


def test_fix_rewrites_the_file(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    root = package(tmp_path)
    _ = (root / "P.lean").write_text("import P.A\nimport P.B\n")
    assert run(monkeypatch, "--fix", str(root)) == 0
    assert (root / "P" / "A.lean").read_text() == "def f := fun x ↦ x\n"
    assert not capsys.readouterr().out


def test_usage(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    assert run(monkeypatch) == 2
    assert capsys.readouterr().err == "usage: leanstyle [--fix] PACKAGE...\n"
