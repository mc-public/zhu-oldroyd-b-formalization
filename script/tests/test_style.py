"""Tests for the hard rules checked against an in-memory repository snapshot."""

from pathlib import Path
import sys
import unittest


SCRIPT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPT))

from project_checks.checks import check_project


LEAN = "OldroydB/Example.lean"
PYTHON = "script/example.py"
MARKDOWN = ".agents-rule/example.md"
STYLE_RULES = ".agents-rule/code-style.md"
DIRECTORY_RULES = ".agents-rule/project-dir-format.md"
TEMPLATE = ".agents-rule/template.md"
RULE_TEXT = """## 文件头

| 字段 | 内容 |
| --- | --- |
| 编写模型 | 示例供应方 / 示例模型 |
| 用途 | 验证规则文档 🧮 |

## 规则流程

1. 判断是否适用。
   - 列出触发条件。
     1. 检查第一种情况。
        - 说明第一种情况的细节。
     2. 检查第二种情况。
   - 记录不适用的情况。
2. 检查完成情况。
   这是长条目的缩进续行。
"""
SOURCE_TEXTS = {
    LEAN: "-- 示例 🧮\ndef exampleValue : Nat := 1\n",
    PYTHON: "# 示例 🧮\nexample_value = 1\n",
    MARKDOWN: RULE_TEXT,
}


def diagnostics(code, files):
    snapshot = {path: (lambda data=data: data) for path, data in files.items()}
    return [violation for violation in check_project(snapshot) if violation.code == code]


def repository_rules(*, include_template=False):
    paths = [STYLE_RULES, DIRECTORY_RULES]
    if include_template:
        paths.append(TEMPLATE)
    return {path: (SCRIPT.parent / path).read_bytes() for path in paths}


class HardRuleTests(unittest.TestCase):
    def assert_accepted(self, code, files):
        self.assertEqual(diagnostics(code, files), [])

    def assert_rejected(self, code, files, path):
        self.assertEqual({violation.path for violation in diagnostics(code, files)}, {path})


class SourceStyleTests(HardRuleTests):
    def test_style01_requires_utf8_without_bom(self):
        for path, text in SOURCE_TEXTS.items():
            good = text.encode("utf-8")
            with self.subTest(path=path, encoding="UTF-8"):
                self.assert_accepted("STYLE01", {path: good})
            with self.subTest(path=path, encoding="UTF-8 with BOM"):
                self.assert_rejected("STYLE01", {path: b"\xef\xbb\xbf" + good}, path)
            with self.subTest(path=path, encoding="invalid UTF-8"):
                self.assert_rejected("STYLE01", {path: good + b"\xff\n"}, path)

    def test_style02_rejects_tabs_and_trailing_whitespace(self):
        for path, text in SOURCE_TEXTS.items():
            accepted = {"ordinary spaces": text, "CRLF": text.replace("\n", "\r\n")}
            rejected = {
                "interior tab": text.replace(" ", "\t", 1),
                "trailing space": text.replace("\n", " \n", 1),
                "whitespace-only line": text + "  \n",
            }
            for variant, value in accepted.items():
                with self.subTest(path=path, variant=variant):
                    self.assert_accepted("STYLE02", {path: value.encode("utf-8")})
            for variant, value in rejected.items():
                with self.subTest(path=path, variant=variant):
                    self.assert_rejected("STYLE02", {path: value.encode("utf-8")}, path)

    def test_style03_accepts_lf_crlf_and_empty_files(self):
        for path, text in SOURCE_TEXTS.items():
            for ending in ("\n", "\r\n"):
                with self.subTest(path=path, ending=ending):
                    data = text.replace("\n", ending).encode("utf-8")
                    self.assert_accepted("STYLE03", {path: data})
            with self.subTest(path=path, data="empty"):
                self.assert_accepted("STYLE03", {path: b""})

    def test_style03_rejects_missing_terminal_newline_and_bare_cr(self):
        for path, text in SOURCE_TEXTS.items():
            before, last, _ = text.rsplit("\n", 2)
            variants = {
                "missing terminal newline": text.removesuffix("\n"),
                "interior bare CR": before + "\r" + last + "\n",
                "terminal bare CR": text.removesuffix("\n") + "\r",
            }
            for variant, value in variants.items():
                with self.subTest(path=path, variant=variant):
                    self.assert_rejected("STYLE03", {path: value.encode("utf-8")}, path)

    def test_style04_counts_source_code_points_including_indent_and_markup(self):
        examples = (
            (LEAN, 100, "  -- "),
            (PYTHON, 100, "  # "),
            (MARKDOWN, 80, "   - "),
        )
        for path, limit, prefix in examples:
            for width in (limit - 1, limit, limit + 1):
                with self.subTest(path=path, width=width):
                    body = ("段🧮e\u0301" * limit)[: width - len(prefix)]
                    data = (SOURCE_TEXTS[path] + prefix + body + "\n").encode("utf-8")
                    if width <= limit:
                        self.assert_accepted("STYLE04", {path: data})
                    else:
                        self.assert_rejected("STYLE04", {path: data}, path)

    def test_source_style_does_not_apply_to_other_markdown(self):
        data = b"\xef\xbb\xbf\t" + b"x" * 101 + b" \r"
        files = {"README.md": data, ".agents/README.md": data}
        for code in ("STYLE01", "STYLE02", "STYLE03", "STYLE04", "STYLE05"):
            with self.subTest(code=code):
                self.assert_accepted(code, files)


class RuleDocumentTests(HardRuleTests):
    def test_style05_accepts_two_sections_and_nested_lists(self):
        self.assert_accepted("STYLE05", {MARKDOWN: RULE_TEXT.encode("utf-8")})
        self.assert_accepted("STYLE05", repository_rules(include_template=True))

    def test_style05_requires_exactly_the_two_named_sections(self):
        variants = {
            "missing workflow": RULE_TEXT.partition("## 规则流程")[0],
            "wrong heading": RULE_TEXT.replace("## 文件头", "## 背景", 1),
            "third section": RULE_TEXT + "\n## 附录\n\n1. 补充内容。\n",
            "preamble": "文档序言。\n\n" + RULE_TEXT,
        }
        for variant, text in variants.items():
            with self.subTest(variant=variant):
                self.assert_rejected("STYLE05", {MARKDOWN: text.encode("utf-8")}, MARKDOWN)

    def test_style05_header_allows_only_the_two_required_table_fields(self):
        split_at = "\n## 规则流程"
        variants = {
            "extra field": RULE_TEXT.replace(split_at, "| 文件名 | example.md |\n" + split_at),
            "missing field": RULE_TEXT.replace("| 用途 | 验证规则文档 🧮 |\n", ""),
            "duplicate field": RULE_TEXT.replace(split_at, "| 用途 | 重复 |\n" + split_at),
            "header prose": RULE_TEXT.replace(split_at, "独立说明。\n\n" + split_at),
            "second table": RULE_TEXT.replace(
                split_at, "\n| 其他 | 表格 |\n| --- | --- |\n| 示例 | 内容 |\n" + split_at
            ),
        }
        for variant, text in variants.items():
            with self.subTest(variant=variant):
                self.assert_rejected("STYLE05", {MARKDOWN: text.encode("utf-8")}, MARKDOWN)

    def test_style05_workflow_rejects_standalone_prose_and_wrong_list_start(self):
        variants = {
            "standalone prose": RULE_TEXT + "\n这是脱离列表的散文。\n",
            "start at two": RULE_TEXT.replace("1. 判断", "2. 判断", 1),
            "unnumbered top level": RULE_TEXT.replace("1. 判断", "- 判断", 1),
        }
        for variant, text in variants.items():
            with self.subTest(variant=variant):
                self.assert_rejected("STYLE05", {MARKDOWN: text.encode("utf-8")}, MARKDOWN)

    def test_style06_current_markers_agree_with_the_registry(self):
        self.assert_accepted("STYLE06", repository_rules(include_template=True))

    def test_style06_rejects_an_unregistered_hard_rule(self):
        files = repository_rules()
        files[MARKDOWN] = (RULE_TEXT + "   - 【硬性 STYLE99】未知检查。\n").encode("utf-8")
        self.assert_rejected("STYLE06", files, MARKDOWN)

    def test_style06_rejects_a_duplicate_hard_rule(self):
        files = repository_rules()
        files[STYLE_RULES] += "   - 【硬性 STYLE01】重复检查。\n".encode("utf-8")
        self.assert_rejected("STYLE06", files, STYLE_RULES)

    def test_style06_rejects_a_registered_rule_without_a_marker(self):
        files = repository_rules()
        marker = "【硬性 STYLE01】".encode("utf-8")
        self.assertIn(marker, files[STYLE_RULES])
        files[STYLE_RULES] = files[STYLE_RULES].replace(marker, b"", 1)
        self.assertEqual(
            [(violation.path, violation.line) for violation in diagnostics("STYLE06", files)],
            [(STYLE_RULES, None)],
        )


class DependencyDirectionTests(HardRuleTests):
    def test_dir03_rejects_draft_imports_from_official_modules(self):
        for path in ("OldroydB.lean", "OldroydB/Energy/Example.lean"):
            for module in ("Draft", "Draft.Detail"):
                with self.subTest(path=path, module=module):
                    data = f"import {module}\n".encode("utf-8")
                    self.assert_rejected("DIR03", {path: data}, path)

    def test_dir03_checks_only_exact_import_and_directory_roots(self):
        other_imports = b"import Drafted\nimport draft.Detail\nimport OldroydB.Draft\n"
        draft_import = b"import Draft.Detail\n"
        files = {
            "OldroydB.lean": other_imports,
            LEAN: other_imports,
            "Draft.lean": draft_import,
            "Draft/Example.lean": draft_import,
            "OldroydBExtra.lean": draft_import,
            "OldroydBBackup/Example.lean": draft_import,
            "scripts/OldroydB/Example.lean": draft_import,
        }
        self.assert_accepted("DIR03", files)

    def test_dir03_ignores_nested_and_line_comments(self):
        data = (
            b"/- Outer block comment.\n"
            b"/- Nested block comment. -/\n"
            b"import Draft.Nested\n"
            b"-/\n"
            b"-- import Draft.Line\n"
            b"import OldroydB.Draft -- import Draft.AfterImport\n"
            b'def exampleText := "import Draft.FromString"\n'
        )
        self.assert_accepted("DIR03", {LEAN: data})

    def test_dir03_recognizes_multiline_modified_import_of_quoted_draft(self):
        data = (
            "module\n"
            "prelude\n"
            "import Mathlib\n"
            "public meta import all /- Outer /- nested -/ comment.\n"
            "-/\n"
            "  «Draft».Global\n"
        ).encode("utf-8")
        self.assertEqual(
            [(violation.path, violation.line) for violation in diagnostics("DIR03", {LEAN: data})],
            [(LEAN, 6)],
        )


if __name__ == "__main__":
    unittest.main()
