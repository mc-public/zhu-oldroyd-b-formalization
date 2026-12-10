# Lean engineering rules

- Follow the pinned Lean/Mathlib versions and Mathlib style. Use narrow imports, named lemmas, and incremental builds. Commit changes to `lean-toolchain` and `lake-manifest.json` together with dependency updates.
- Work from `blueprint/nodes.yaml`. Tie new statements to the published paper and make hidden hypotheses, solution regularity, norms, parameter ranges, and constant uniformity explicit. Record any departure; never weaken a statement to close a proof.
- Use draft branches for `sorry`; do not merge `sorry`, `admit`, custom axioms, or unchecked scaffolding into `main`. Expose unresolved external mathematics as named hypotheses and track them in `formalization.yaml`. Do not label conditional results as unconditional.
- Add every claimed result to `scripts/Audit.lean` with `#print axioms`. Audit reused PaperLib results transitively; an ordinary `theorem`/`by` does not exclude megatheorems. The allowed kernel axioms are `propext`, `Classical.choice`, `Quot.sound`.
- Before merging, run `lake build` and `python scripts/check.py`. Review statement fidelity separately from compiler checks. Keep proof changes focused and never commit source PDFs or page renders.

## Agent entry points

- On first reading this file, any agent that intends to modify the project
  **must read every file matching `.agents-rule/*.md` in full before editing**,
  including the [template](.agents-rule/template.md). The template is a form,
  not an active rule. Use the [Agent work index](.agents/README.md) for the
  statement contract, dependency plan, and verification inventory.
- Apply only user-confirmed, active soft rules relevant to the task. They do
  not override the engineering rules above. Do not add or change soft rules
  without user authorization.
- When the user explicitly instructs you to change a soft rule, review all
  soft-rule documents and remove every conflicting provision. Do not keep
  contradictory rules alongside the replacement, even as deprecated text.
  Preserve unrelated rules. If an enforced requirement changes, update its
  registry, checker, and tests together.

## Project README

- [README.md](README.md) introduces the mathematical library: its subject,
  main definitions and results, and what has been formalized. Keep build and
  contributor procedures in the [development guide](docs/development.md).
- Do not put nontechnical information or chronological activity logs in the
  README. Never hard-code absolute filesystem paths for the current host.

## Draft and verification commands

- Run `python script/check.py` for the project rules and
  `python -m unittest discover -s script/tests` after changing the checks.
  The commit hook checks the Git index; see the development guide for setup.
- Run `lake build` for the default formal library target.
- Run `lake build Draft`, then `python scripts/check_draft.py` to verify the
  statement inventory. On `main` this target contains only proved compatibility
  names. Open statements belong on the research draft branch; the inventory
  check does not replace the merge gate.
- Run `lake env lean scripts/Audit.lean` for the default target's kernel audit.
- `python scripts/check.py` remains the merge gate and must reject draft
  placeholders until they are removed.
