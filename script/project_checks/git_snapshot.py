"""Read either Git's whole index or the current set of committable worktree files."""

from functools import partial
from pathlib import Path
import stat
import subprocess


class SnapshotError(ValueError):
    """Git did not provide a readable snapshot."""


def git_bytes(root: Path, *args: str) -> bytes:
    run = subprocess.run(["git", *args], cwd=root, capture_output=True)
    if run.returncode:
        raise SnapshotError(run.stderr.decode("utf-8", "replace").strip() or "Git failed")
    return run.stdout


def _index_blob(root: Path, mode: str, oid: str) -> bytes:
    if mode not in {"100644", "100755"}:
        raise SnapshotError(f"Expected an ordinary file, found Git mode {mode}")
    return git_bytes(root, "cat-file", "blob", oid)


def _worktree_blob(root: Path, path: str) -> bytes:
    target = root / path
    info = target.lstat()
    if not stat.S_ISREG(info.st_mode) or target.resolve() != target:
        raise SnapshotError("Expected an ordinary file within the worktree (no links)")
    return target.read_bytes()


def project_snapshot(root: Path, *, staged: bool = False):
    """Return path-to-bytes readers. A commit check never reads unstaged source contents."""
    root = root.resolve()
    if staged:
        records = git_bytes(root, "ls-files", "--stage", "-z").split(b"\0")
        readers = {}
        for record in filter(None, records):
            meta, path_bytes = record.split(b"\t", 1)
            mode, oid, stage = meta.decode("ascii").split()
            path = path_bytes.decode("utf-8")
            if stage != "0":
                raise SnapshotError(f"Unmerged index entry: {path}")
            readers[path] = partial(_index_blob, root, mode, oid)
        return readers
    records = git_bytes(root, "ls-files", "--cached", "--others", "--exclude-standard", "-z")
    paths = (p.decode("utf-8") for p in records.split(b"\0") if p)
    return {p: partial(_worktree_blob, root, p) for p in paths if (root / p).exists()
            or (root / p).is_symlink()}
