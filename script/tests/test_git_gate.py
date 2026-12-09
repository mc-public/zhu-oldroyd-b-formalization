"""Exercise the shipped pre-commit hook in a disposable Git repository."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1]
ROOT = SCRIPT.parent
sys.path.insert(0, str(SCRIPT))

from project_checks.checks import REQUIRED


def invoke_git(root: Path, *args: str):
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith("GIT_")}
    env.update({
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
        "PYTHONDONTWRITEBYTECODE": "1", "PYTHONIOENCODING": "utf-8",
        "PATH": str(Path(sys.executable).parent) + os.pathsep + env.get("PATH", ""),
    })
    return subprocess.run(["git", *args], cwd=root, env=env, capture_output=True, timeout=30)


@unittest.skipUnless(shutil.which("git"), "Git is required for the hook integration test")
class GitGateTests(unittest.TestCase):
    def must_git(self, root, *args):
        result = invoke_git(root, *args)
        self.assertEqual(result.returncode, 0, result.stderr.decode("utf-8", "replace"))

    def test_commit_rejects_staged_violation_even_with_clean_worktree_copy(self):
        with tempfile.TemporaryDirectory(prefix="project-rules-") as tmp:
            root = Path(tmp).resolve()
            self.must_git(root, "init", "-q", "--template=")
            self.must_git(root, "config", "user.name", "Policy test")
            self.must_git(root, "config", "user.email", "policy@example.invalid")
            self.must_git(root, "config", "core.autocrlf", "false")
            self.must_git(root, "config", "core.hooksPath", ".githooks")

            fixtures = REQUIRED | {".gitattributes", ".gitignore"} | {
                p.relative_to(ROOT).as_posix() for p in (SCRIPT / "project_checks").glob("*.py")
            }
            for rel in fixtures:
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / rel, path)
            hook = root / ".githooks/pre-commit"
            hook.chmod(0o755)
            self.must_git(root, "add", "--", *sorted(fixtures))
            self.must_git(root, "add", "--chmod=+x", "--", ".githooks/pre-commit")
            self.must_git(root, "commit", "-qm", "Valid fixture")

            path = root / "OldroydB/Example.lean"
            path.parent.mkdir()
            path.write_bytes(b"--\tbad in index\n")
            self.must_git(root, "add", "--", "OldroydB/Example.lean")
            path.write_bytes(b"-- valid only in worktree\n")
            result = invoke_git(root, "commit", "-qm", "Bad content")
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b"OldroydB/Example.lean:1: [STYLE02]", result.stderr)

            self.must_git(root, "add", "--", "OldroydB/Example.lean")
            path.write_bytes(b"--\tbad only in worktree\n")
            self.must_git(root, "commit", "-qm", "Fixed index")
