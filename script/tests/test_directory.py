"""Checks for project layout that do not require a filesystem or Lean installation."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from project_checks.checks import REQUIRED, check_project


def violations(code, *paths):
    files = {path: bytes for path in paths}
    return {issue.path for issue in check_project(files) if issue.code == code}


class DirectoryTests(unittest.TestCase):
    def test_dir01_allows_entry_points_and_capitalized_module_paths(self):
        self.assertEqual(violations(
            "DIR01", "OldroydB.lean", "Draft.lean", "scripts/Audit.lean",
            "Draft/Linearized.lean", "OldroydB/Analysis/L2Projection.lean",
        ), set())

    def test_dir01_rejects_unapproved_lean_roots_and_nonmodule_names(self):
        paths = {
            "Scratch.lean", "notes/Proof.lean", "OldroydB/small.lean",
            "OldroydB/Sub_dir/Proof.lean", "Draft/Proof.LEAN",
        }
        self.assertEqual(violations("DIR01", *paths), paths)

    def test_dir02_requires_every_entry_as_an_ordinary_file(self):
        self.assertEqual(violations("DIR02", *REQUIRED), set())
        self.assertEqual(violations("DIR02", *(REQUIRED - {"AGENTS.md"})), {"AGENTS.md"})

        def not_regular():
            raise ValueError("Expected an ordinary file, found Git mode 120000")

        issues = check_project({**dict.fromkeys(REQUIRED, bytes), "CLAUDE.md": not_regular})
        self.assertEqual([i.path for i in issues if i.code == "DIR02"], ["CLAUDE.md"])

    def test_dir04_detects_case_only_directory_names_with_distinct_files(self):
        self.assertEqual(violations("DIR04", "OldroydB/Defs.lean", "OldroydB/Main.lean"), set())
        self.assertEqual(violations("DIR04", "Docs/Intro.md", "docs/More.md"), {"docs/More.md"})

    def test_dir05_rejects_only_the_listed_artifacts(self):
        forbidden = {
            "paper.PDF", "figures/01.png", "OldroydB/Foo.olean", "OldroydB/Foo.ilean",
            ".lake/packages/example", "script/__pycache__/check.pyc", ".venv/bin/python",
            "x/.env", "x/.env.local",
        }
        self.assertEqual(violations("DIR05", *forbidden), forbidden)
        self.assertEqual(violations("DIR05", "README.md", "data/env_example.txt"), set())
