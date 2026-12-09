"""Check source policy and the kernel axiom footprint of registered results."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    for name in tracked:
        if name.lower().endswith((".pdf", ".png")):
            return f"Source media must not be tracked: {name}"
    sources = {ROOT / name for name in tracked if name.endswith(".lean")}
    sources.update((ROOT / "OldroydB").rglob("*.lean"))
    sources.add(ROOT / "OldroydB.lean")
    for path in sorted(sources):
        text = path.read_text(encoding="utf-8")
        # Conservative lexical policy; the kernel audit is a separate check.
        for line_no, line in enumerate(text.splitlines(), 1):
            if re.search(r"\b(?:sorry|admit|axiom|axioms)\b", line.split("--", 1)[0]):
                if not (path == ROOT / "scripts/Audit.lean" and line.startswith("#print axioms ")):
                    return f"Forbidden token at {path.relative_to(ROOT)}:{line_no}"
    audit = ROOT / "scripts/Audit.lean"
    count = len(re.findall(r"^#print axioms ", audit.read_text(encoding="utf-8"), re.M))
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(audit)],
                         cwd=ROOT, capture_output=True, encoding="utf-8")
    print(run.stdout, end="")
    print(run.stderr, end="", file=sys.stderr)
    reports = re.findall(
        r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms", run.stdout
    )
    if run.returncode or len(reports) != count:
        return "Lean audit failed or did not report all requested results"
    for report in reports:
        unexpected = {x.strip() for x in report.split(",") if x.strip()} - ALLOWED
        if unexpected:
            return f"Nonstandard axiom dependencies: {sorted(unexpected)}"
    print(f"Source policy passed; {count} registered results audited")


if __name__ == "__main__":
    sys.exit(main())
