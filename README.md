# Nonadditivity of the unassisted classical capacity of quantum channels

This repository contains the manuscript and a Lean 4 proof of its main theorem. There exist two finite-dimensional quantum channels whose joint channel has one-use Holevo information strictly greater than the sum of their individual classical capacities. Each individual capacity already allows coding over arbitrarily many channel uses. [Paper (PDF)](solution.pdf) · [Proof path](PROOF-PATH.md)

## The theorem

There is one pair of finite Kraus channels $T,S$ satisfying

$$
C(T)+C(S) \lt \chi(T\otimes S) \le C(T\otimes S).
$$

Here $\chi$ is the one-use Holevo information in bits. Lean defines $C$ as the supremum of the normalized Holevo information over all positive tensor powers. The Holevo–Schumacher–Westmoreland coding theorem gives its operational interpretation. The critical quantifier occurs in the entropy proof, which chooses one finite displacement family and one positive margin **before** quantifying over all positive blocklengths and all input states. [Main statement](lean/verification/MainChallenge.lean) · [Uniform entropy statement](lean/verification/StrictShortfallChallenge.lean)

| Result | Lean declaration | Proof |
| --- | --- | --- |
| Strict entropy shortfall at every blocklength | `Nonadditivity.fixedMaskEntropyShortfall` | [FixedShortfall.lean](lean/CapacityGap/FixedShortfall.lean) |
| Theorem 1, both capacity inequalities for the same pair | `Nonadditivity.unassistedClassicalCapacitySeparation` | [CapacitySeparation.lean](lean/CapacityGap/CapacitySeparation.lean) |

## Verification

Both declarations passed the pinned Lean Comparator against separate frozen statements. Comparator checked the allowed axioms and replayed the exported proofs in Lean’s default kernel. The dedicated axiom check requires exactly `propext`, `Classical.choice`, and `Quot.sound` for each result. The receipts include source hashes and the digests of the checked libraries and logs. [Axiom check](lean/FinalCheck.lean) · [Comparator receipts](lean/verification/strict-receipts.json) · [Verification instructions](lean/verification/README.md)

## Reproduce the checks

Install Git, Python 3, and [elan](https://github.com/leanprover/elan). From the repository root on macOS or Linux, run the following commands. The project pins Lean 4.30.0 and its Lake dependencies. The bootstrap retrieves the finite-channel model at its recorded commit and applies the two proof ports. [Dependency manifest](lean/lake-manifest.json)

```sh
cd lean
python3 scripts/bootstrap_model.py
lake exe cache get
lake build +CapacityGap
lake env lean FinalCheck.lean
```

To replay both frozen theorems from the library you just built, run these commands in the same directory. On macOS the checker uses the included sandbox adapter. On Linux it requires the upstream Landrun executable on your path. [Linux setup and sandbox instructions](lean/verification/README.md#trusted-inputs-and-sandbox)

```sh
verification/setup-tools.sh
python3 verification/check.py strict --compiled
python3 verification/check.py main --compiled
```

## Errata and deviations

The comparison with the main manuscript records zero confirmed errata and four deviations covering the operational interpretation, chart sizes, proof constants, and choice of rows in the recovery argument. The numerical supplement has zero recorded errata and one scope deviation. Its explicit lower bound is a separate open Lean challenge. The verified capacity theorem establishes a strictly positive gap. [Comparison with the manuscripts](docs/ERRATA-AND-DEVIATIONS.md) · [Numerical supplement (PDF)](research/verification/quantitative_capacity_gap.pdf) · [Quantitative challenge](lean/verification/QuantitativeChallenge.lean)

The manuscript sources, detailed formalization notes, and attribution are available alongside the proofs. The attribution file records dependency notices, AI assistance, and the license status of the original material. [Main TeX](solution.tex) · [Supplement TeX](research/verification/quantitative_capacity_gap.tex) · [Lean guide](lean/README.md) · [Attribution and citation](ATTRIBUTION.md)
