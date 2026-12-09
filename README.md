# Zhu Oldroyd–B formalization

Lean 4 project for Yi Zhu, *Global small solutions of 3D incompressible Oldroyd-B model without damping mechanism*, J. Funct. Anal. 274 (2018), 2039–2060 ([DOI](https://doi.org/10.1016/j.jfa.2017.09.002)). The published version is the statement reference. No paper results are formalized yet.

Install Lean through elan, then run `lake exe cache get`, `lake build`, and `python scripts/check.py` from this directory. The toolchain, Mathlib revision, and transitive dependency lockfile are committed. PaperLib v4.36.0 is a candidate dependency, not yet imported; audit the specific declarations before integrating them.

See [engineering rules](AGENTS.md), [dependency plan](blueprint/nodes.yaml), and [verification status](formalization.yaml). Do not commit the publisher PDF, rendered pages, credentials, or build output.
