# Developing the Zhu Oldroyd–B formalization

See the [engineering rules](../AGENTS.md), [directory rules](../.agents-rule/project-dir-format.md),
and [code style](../.agents-rule/code-style.md) before editing.

## Lean builds and audits

Install Lean through elan and use the pinned toolchain and dependencies. Run commands from the
repository root:

```sh
lake build
lake env lean scripts/Audit.lean
```

The default target builds the formal library. On a draft branch, run `lake build Draft` and
`python scripts/check_draft.py` to check theorem signatures and registered open proofs. The separate
merge gate, `python scripts/check.py`, rejects draft placeholders. Having a type-checked signature
with a placeholder is not a proof.

[PaperLib v4.36.0](https://github.com/google-deepmind/formal-papers/tree/v4.36.0) is pinned as the
`FormalPapers` Lake package. Its modules are not imported by the current definitions. Import only
what is needed and audit the declarations used. `lake exe mathlib/cache get` fetches prebuilt Mathlib
artifacts; `lake exe FormalPapers/cache get` is the upstream aggregate cache helper and requires Bash.
The PaperLib release contains paths differing only in case, so use a case-sensitive checkout when
building the full library. Keep caches in a location with enough space, outside version control;
set `LAKE_CACHE_DIR` and `MATHLIB_CACHE_DIR` to local cache locations as needed.

## Project policy checks

The checker uses Git and Python 3.10+ and has no extra Python package dependencies.

```sh
python script/check.py
python -m unittest discover -s script/tests
```

Enable the [pre-commit hook](../.githooks/pre-commit) once per checkout:

```sh
git config --local core.hooksPath .githooks
```

If you already use a hook manager, call `python script/check.py --staged` from your pre-commit hook
instead. That command checks the entire staged snapshot, not the working tree. Stage policy documents
and their checker together when updating them. CI runs the unit tests and the staged check;
neither replaces the Lean build or kernel-axiom audit.
