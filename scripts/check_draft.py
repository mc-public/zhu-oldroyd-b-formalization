"""Check the statement inventory against Lean. Run `lake build Draft` first.

The research draft can register open statements that depend on sorryAx. On main this
checks only the proved compatibility names. It never replaces the no-placeholders
merge gate. The manifest uses JSON (valid YAML).
"""
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
NAME = r"[A-Za-z_][A-Za-z_0-9']*"


def main():
    status = json.loads((ROOT / "formalization.yaml").read_text(encoding="utf-8"))["status"]
    open_goals, closed = set(status["sorries"]), set(status["proved_results"])
    if open_goals & closed:
        return "A result cannot be both open and closed"
    expected = open_goals | closed
    declared = set()
    for path in sorted((ROOT / "Draft").glob("*.lean")):
        src = path.read_text(encoding="utf-8")
        # The draft modules deliberately use one explicit namespace each.
        ns, = re.findall(r"^namespace ([\w.]+)$", src, re.M)
        declared.update(f"{ns}.{name}" for name in re.findall(rf"^theorem ({NAME})\b", src, re.M))
    if declared != expected:
        return f"Declaration/manifest mismatch: {sorted(declared ^ expected)}"
    query = "import Draft\n" + "".join(f"#print axioms {n}\n" for n in sorted(expected))
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=query,
                            capture_output=True, encoding="utf-8")
    print(result.stdout, end="")
    print(result.stderr, end="", file=sys.stderr)
    if result.returncode:
        return "Lean could not inspect every declaration"
    seen = set()
    for name, _, dependencies in re.findall(
        r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", result.stdout
    ):
        axioms = {a.strip() for a in dependencies.split(",") if a.strip()}
        if axioms - STANDARD != ({"sorryAx"} if name in open_goals else set()):
            return f"Unexpected trust basis for {name}: {sorted(axioms)}"
        seen.add(name)
    if seen != expected:
        return f"Missing/unexpected Lean reports: {sorted(seen ^ expected)}"
    print(f"{len(seen)} checked declarations; {len(open_goals)} open, {len(closed)} proved.")


if __name__ == "__main__":
    sys.exit(main())
