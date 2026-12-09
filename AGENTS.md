# Lean engineering rules

- Follow the pinned Lean/Mathlib versions and Mathlib style. Use narrow imports, named lemmas, and incremental builds. Commit changes to `lean-toolchain` and `lake-manifest.json` together with dependency updates.
- Work from `blueprint/nodes.yaml`. Tie new statements to the published paper and make hidden hypotheses, solution regularity, norms, parameter ranges, and constant uniformity explicit. Record any departure; never weaken a statement to close a proof.
- Use draft branches for `sorry`; do not merge `sorry`, `admit`, custom axioms, or unchecked scaffolding into `main`. Expose unresolved external mathematics as named hypotheses and track them in `formalization.yaml`. Do not label conditional results as unconditional.
- Add every claimed result to `scripts/Audit.lean` with `#print axioms`. Audit reused PaperLib results transitively; an ordinary `theorem`/`by` does not exclude megatheorems. The allowed kernel axioms are `propext`, `Classical.choice`, `Quot.sound`.
- Before merging, run `lake build` and `python scripts/check.py`. Review statement fidelity separately from compiler checks. Keep proof changes focused and never commit source PDFs or page renders.
