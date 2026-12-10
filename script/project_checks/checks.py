"""Static repository policy. The caller supplies one consistent file snapshot."""

from collections import Counter
from collections.abc import Callable, Iterator, Mapping
from dataclasses import dataclass
from pathlib import PurePosixPath
import re

RULE_DIR = ".agents-rule/"
DIRECTORY_DOC = RULE_DIR + "project-dir-format.md"
STYLE_DOC = RULE_DIR + "code-style.md"
POLICY_DOCS = {
    **{f"DIR{i:02d}": DIRECTORY_DOC for i in range(1, 6)},
    **{f"STYLE{i:02d}": STYLE_DOC for i in range(1, 7)},
}
REQUIRED = frozenset({
    "AGENTS.md", "CLAUDE.md", "README.md", ".agents/README.md",
    RULE_DIR + "template.md", DIRECTORY_DOC, STYLE_DOC,
    "OldroydB.lean", "Draft.lean", "lean-toolchain", "lakefile.toml",
    "lake-manifest.json", "formalization.yaml", "blueprint/nodes.yaml",
    "script/check.py", "script/project_checks/__init__.py", "script/tests/test_style.py",
    ".githooks/pre-commit",
})
LEAN_ROOTS = {"OldroydB", "Draft", "scripts"}
LEAN_ENTRIES = {"OldroydB.lean", "Draft.lean"}
LEAN_COMPONENT = re.compile(r"[A-Z][A-Za-z0-9]*\Z")
FORBIDDEN_SUFFIX = {".pdf", ".png", ".olean", ".ilean", ".pyc"}
FORBIDDEN_PART = {".lake", ".venv", "__pycache__", ".env"}
HEADINGS = ["## 文件头", "## 规则流程"]
TABLE_FIELDS = ["字段", "---", "编写模型", "用途"]
LIST_ITEM = re.compile(r"^( *)([-+*]|[1-9][0-9]*[.)]) +(\S.*)$")
MARKER = re.compile(r"【硬性 ([A-Z]+[0-9]{2})】")
TOKEN = re.compile(r'«[^»]*»|[\w\']+|[^\s]', re.UNICODE)


@dataclass(frozen=True)
class Violation:
    """A failed check at a file path and optionally a one-based source line."""

    code: str
    path: str
    message: str
    line: int | None = None

    def __str__(self):
        suffix = f":{self.line}" if self.line is not None else ""
        return f"{self.path}{suffix}: [{self.code}] {self.message}"


def check_style(path: str, raw: bytes, limit: int) -> tuple[list[Violation], list[str]]:
    violations = []
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return [Violation("STYLE01", path, f"Invalid UTF-8 at byte {exc.start + 1}")], []
    if text.startswith("\ufeff"):
        violations.append(Violation("STYLE01", path, "UTF-8 BOM is not allowed", 1))
        text = text.removeprefix("\ufeff")
    if (raw and not raw.endswith(b"\n")) or "\r" in text.replace("\r\n", ""):
        violations.append(Violation("STYLE03", path, "Use LF or CRLF and end with a newline"))
    lines = text.replace("\r\n", "\n").split("\n")
    for num, line in enumerate(lines, 1):
        if "\t" in line or line != line.rstrip():
            violations.append(Violation("STYLE02", path, "Tab or trailing whitespace", num))
        if len(line) > limit:
            violations.append(Violation("STYLE04", path, f"{len(line)} chars; limit {limit}", num))
    return violations, lines


def check_rule_format(path: str, lines: list[str]) -> Iterator[Violation]:
    headings = [(i, s) for i, s in enumerate(lines) if re.match(r"^ {0,3}#{1,6}\s", s)]
    if [s for _, s in headings] != HEADINGS or headings[0][0] != 0:
        yield Violation("STYLE05", path, "Expected exactly 文件头 and 规则流程, in that order")
        return
    body = headings[1][0]
    rows = [s for s in lines[1:body] if s.strip()]
    cells = [re.fullmatch(r"\|\s*([^|]+?)\s*\|\s*([^|]+?)\s*\|", s) for s in rows]
    if any(c is None for c in cells) or [c[1].strip() for c in cells] != TABLE_FIELDS or (
        [c[2].strip() for c in cells[:2]] != ["内容", "---"]
        or any(not c[2].strip() for c in cells[2:])
    ):
        yield Violation("STYLE05", path, "Header must contain only the model/purpose table")
    outer = 0
    levels: list[tuple[int, int]] = []
    for i in range(body + 1, len(lines)):
        s = lines[i]
        if not s.strip():
            continue
        item = LIST_ITEM.match(s)
        indent = len(s) - len(s.lstrip(" "))
        if item:
            while levels and indent <= levels[-1][0]:
                levels.pop()
            if indent == 0:
                outer += 1
                if item[2] not in (f"{outer}.", f"{outer})"):
                    yield Violation("STYLE05", path, f"Expected top-level step {outer}", i + 1)
            elif not levels or indent < levels[-1][1]:
                yield Violation("STYLE05", path, "Subitem must align with its parent text", i + 1)
            levels.append((indent, item.start(3)))
        elif not levels or indent < levels[-1][1]:
            yield Violation(
                "STYLE05", path, "Use a list item or an indented continuation", i + 1
            )
    if not outer:
        yield Violation("STYLE05", path, "Workflow needs at least one numbered step", body + 1)


def _lean_header_tokens(text: str) -> Iterator[tuple[str, int]]:
    """Read Lean header tokens, skipping line comments and nested block comments."""
    i, line = 0, 1
    while i < len(text):
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    line += text[i] == "\n"
                    i += 1
        elif text[i].isspace():
            line += text[i] == "\n"
            i += 1
        else:
            match = TOKEN.match(text, i)
            if not match:
                return
            yield match[0], line
            i = match.end()


def draft_import_lines(text: str) -> Iterator[int]:
    tokens = iter(_lean_header_tokens(text))
    token, line = next(tokens, ("", 1))
    if token == "module":
        token, line = next(tokens, ("", 1))
    if token == "prelude":
        token, line = next(tokens, ("", 1))
    while token in {"public", "private", "meta", "import"}:
        while token in {"public", "private", "meta"}:
            token, line = next(tokens, ("", 1))
        if token != "import":
            return
        name, name_line = next(tokens, ("", line))
        if name == "all":
            name, name_line = next(tokens, ("", line))
        if name in {"Draft", "«Draft»"}:
            yield name_line
        token, line = next(tokens, ("", line))
        while token == ".":
            next(tokens, None)
            token, line = next(tokens, ("", line))


def check_project(files: Mapping[str, Callable[[], bytes]]) -> list[Violation]:
    """Check every eligible path without inspecting ignored or external files."""
    issues: list[Violation] = []
    prefixes: dict[str, str] = {}
    seen_markers: Counter[str] = Counter()
    for path in sorted(REQUIRED.difference(files)):
        issues.append(Violation("DIR02", path, "Required project entry is missing"))
    for path, read in sorted(files.items()):
        p = PurePosixPath(path)
        suffix = p.suffix.lower()
        for n in range(1, len(p.parts) + 1):
            prefix = "/".join(p.parts[:n])
            previous = prefixes.setdefault(prefix.casefold(), prefix)
            if previous != prefix:
                issues.append(Violation("DIR04", path, f"Case collision: {prefix} vs {previous}"))
                break
        if suffix in FORBIDDEN_SUFFIX or any(
            part.casefold() in FORBIDDEN_PART or part.casefold().startswith(".env.")
            for part in p.parts
        ):
            issues.append(Violation("DIR05", path, "Do not add local artifacts or source media"))
        is_lean = suffix == ".lean"
        is_rule = path.startswith(RULE_DIR) and suffix == ".md"
        if is_lean and (
            p.suffix != ".lean" or (path not in LEAN_ENTRIES and (
                len(p.parts) < 2 or p.parts[0] not in LEAN_ROOTS
            )) or not all(LEAN_COMPONENT.fullmatch(x) for x in (*p.parts[1:-1], p.stem))
        ):
            issues.append(Violation("DIR01", path, "Invalid Lean module path"))
        if not (path in REQUIRED or is_lean or is_rule or suffix == ".py"):
            continue
        try:
            raw = read()
        except (OSError, ValueError) as exc:
            issues.append(Violation("DIR02" if path in REQUIRED else "IO", path, str(exc)))
            continue
        if not (is_lean or is_rule or suffix == ".py"):
            continue
        basic, lines = check_style(path, raw, 80 if is_rule else 100)
        issues.extend(basic)
        if not lines:
            continue
        if is_lean and (path == "OldroydB.lean" or p.parts[0] == "OldroydB"):
            issues.extend(Violation("DIR03", path, "Production cannot import Draft", n)
                          for n in draft_import_lines("\n".join(lines)))
        if is_rule:
            issues.extend(check_rule_format(path, lines))
            for n, s in enumerate(lines, 1):
                item = LIST_ITEM.match(s)
                if not item or not item[3].startswith("【硬性"):
                    continue
                marker = MARKER.match(item[3])
                if not marker:
                    issues.append(Violation("STYLE06", path, "Malformed hard-rule marker", n))
                    continue
                code = marker[1]
                seen_markers[code] += 1
                if POLICY_DOCS.get(code) != path or seen_markers[code] > 1:
                    issues.append(Violation("STYLE06", path, f"Unexpected marker {code}", n))
    for code, path in sorted(POLICY_DOCS.items()):
        if not seen_markers[code]:
            issues.append(Violation("STYLE06", path, f"Missing marker {code}"))
    return issues
