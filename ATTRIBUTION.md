# Sources and attribution

The manuscript *Nonadditivity of the unassisted classical capacity of quantum channels* is the source for Theorem 1. Its acknowledgments describe the use of OpenAI Codex in the construction, proof, and writing. The Lean development accompanies this manuscript. To cite this version, identify the manuscript title, repository, and Git commit. [Manuscript](solution.pdf) · [TeX source and bibliography](solution.tex)

The release carries no license grant for the original manuscript, supplement, or proof code. Third-party materials retain their own notices and terms.

| Dependency | Use and provenance |
| --- | --- |
| Lean and mathlib | Proof kernel, algebra, analysis, and probability. [Lean toolchain](lean/lean-toolchain) · [Pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/c5ea00351c28e24afc9f0f84379aa41082b1188f) |
| Lean-QIT | Quantum states and entropy inequalities, including strong subadditivity. [Pinned source](https://github.com/QuAIR/Lean-QIT/tree/c1d59b133b56e3d79efb11ee46a728d290f761f5) |
| Holevo-Additivity-Gap | Finite Kraus channels, Holevo information, tensor powers, and regularization. The bootstrap fetches the required sources, retains the notices, and applies two Lean 4.30 compatibility edits. [Bootstrap](lean/scripts/bootstrap_model.py) · [Copyright](https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/COPYRIGHT.md) · [Third-party notices](https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/THIRD_PARTY_NOTICES.md) |
| Lean Comparator | Frozen statement comparison, allowed-axiom check, and kernel replay. [Pinned verifier](https://github.com/leanprover/comparator/tree/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6) |

The proof guide and axiom check follow the organization of Anthropic’s Fermat formalization. The release workflow follows Scott Armstrong’s Lean autoformalization skills. [Fermat repository](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) · [Release skill](https://github.com/scottnarmstrong/LeanAutoformalizationSkills/blob/1837b95b3d5a9fd8d311367603902ad7fe261adf/skills/lean-public-release/SKILL.md)
