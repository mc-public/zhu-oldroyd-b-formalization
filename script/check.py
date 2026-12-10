"""Run all project policy checks, optionally against the whole Git index."""

import argparse
from pathlib import Path
import sys

from project_checks import SnapshotError, check_project, project_snapshot


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="Check the exact Git index snapshot")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    try:
        files = project_snapshot(root, staged=args.staged)
        issues = check_project(files)
    except (OSError, UnicodeError, SnapshotError) as exc:
        print(f"Cannot inspect project: {exc}", file=sys.stderr)
        return 2
    for issue in issues:
        print(issue, file=sys.stderr)
    if issues:
        print(f"Project rules: {len(issues)} violation(s).", file=sys.stderr)
        return 1
    scope = "Git index" if args.staged else "worktree"
    print(f"Project rules passed ({scope}, {len(files)} files).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
