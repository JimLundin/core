from dataclasses import dataclass

from leanstyle.core.rules import fix


@dataclass(frozen=True, slots=True)
class Revision:
    text: str
    changed: bool


def revise(text: str, *, rewrite: bool) -> Revision:
    revised = fix(text) if rewrite else text
    return Revision(revised, changed=revised != text)
