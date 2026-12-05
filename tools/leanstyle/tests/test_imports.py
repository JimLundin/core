from leanstyle.core.imports import missing_imports
from leanstyle.core.rules import Problem


def test_missing_imports_lists_each_module_not_imported() -> None:
    text = "import Core.A\nimport Core.C\n"
    assert missing_imports("Core", text, ["Core.C", "Core.B", "Core.A"]) == (
        Problem(1, 1, "root-imports", "`Core` does not import `Core.B`"),
    )
