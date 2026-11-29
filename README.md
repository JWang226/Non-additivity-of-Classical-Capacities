# Nonadditivity of the unassisted classical capacity of quantum channels

This repository contains the manuscript and a Lean 4 proof of its main theorem. There exist two finite-dimensional quantum channels whose joint channel has one-use Holevo information strictly greater than the sum of their individual classical capacities. Each individual capacity already allows coding over arbitrarily many channel uses. [Paper (PDF)](solution.pdf) · [Proof path](PROOF-PATH.md)

## The theorem

There is one pair of finite Kraus channels $T,S$ satisfying

$$
C(T)+C(S) \lt \chi(T\otimes S) \le C(T\otimes S).
$$

Here $\chi$ is the one-use Holevo information in bits. Lean defines $C$ as the supremum of the normalized Holevo information over all positive tensor powers. The Holevo–Schumacher–Westmoreland coding theorem gives its operational interpretation. The critical quantifier occurs in the entropy proof, which chooses one finite displacement family and one positive margin **before** quantifying over all positive blocklengths and all input states. [Main statement](lean/verification/MainChallenge.lean) · [Uniform entropy statement](lean/verification/StrictShortfallChallenge.lean)

| Result | Lean declaration and proof | Comparator and nanoda |
| --- | --- | --- |
| Strict entropy shortfall at every blocklength | [Nonadditivity.fixedMaskEntropyShortfall](lean/CapacityGap/FixedShortfall.lean) | [Accepted · transcript](lean/verification/nanoda/strict.log) |
| Theorem 1, both capacity inequalities for the same pair | [Nonadditivity.unassistedClassicalCapacitySeparation](lean/CapacityGap/CapacitySeparation.lean) | [Accepted · transcript](lean/verification/nanoda/main.log) |

## Verification

Comparator matched each theorem to its frozen statement. **Lean 4.30.0 and nanoda 0.4.32 independently accepted both exported proofs.** Each proof uses exactly `propext`, `Classical.choice`, and `Quot.sound`. The receipts identify the tool revisions and the SHA-256 hashes of the frozen statements, compiled proof library, and logs. [Axiom check](lean/FinalCheck.lean) · [Comparator receipts](lean/verification/strict-receipts.json) · [Two-kernel receipts](lean/verification/nanoda/receipts.json)

## Reproduce the checks

Install Git, Python 3, and [elan](https://github.com/leanprover/elan). From the repository root on macOS or Linux, run the following commands. The project pins Lean 4.30.0 and its Lake dependencies. The bootstrap retrieves the finite-channel model at its recorded commit and applies the two proof ports. [Dependency manifest](lean/lake-manifest.json)

```sh
cd lean
python3 scripts/bootstrap_model.py
lake exe cache get
lake build +CapacityGap
lake env lean FinalCheck.lean
```

### Comparator

To compare both frozen statements and replay their proofs with Lean's kernel, run these commands in the same directory. On macOS the checker uses the included sandbox adapter. On Linux it requires the upstream Landrun executable on your path. [Linux setup and sandbox instructions](lean/verification/README.md#trusted-inputs-and-sandbox)

```sh
verification/setup-tools.sh
python3 verification/check.py strict --compiled
python3 verification/check.py main --compiled
```

### Comparator with nanoda

To run Comparator with both kernels, build the pinned version of nanoda with Rust and Cargo. Run these commands from `lean/` after building the project and running `verification/setup-tools.sh`. [Pinned nanoda source](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929)

```sh
git clone https://github.com/ammkrn/nanoda_lib.git .lake/verification/tools/nanoda
git -C .lake/verification/tools/nanoda checkout --detach 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
cargo build --release --locked --manifest-path .lake/verification/tools/nanoda/Cargo.toml
export PATH="$PWD/.lake/verification/tools/nanoda/target/release:$PATH"
python3 verification/check.py strict --compiled --nanoda
python3 verification/check.py main --compiled --nanoda
```

With `--nanoda`, Comparator sends the exported proof and its dependencies to nanoda and replays them in Lean. A successful run prints both `Nanoda kernel accepts the solution` and `Lean default kernel accepts the solution`.

## Errata and deviations

The comparison with the main manuscript records zero confirmed errata and four deviations covering the operational interpretation, chart sizes, proof constants, and choice of rows in the recovery argument. The numerical supplement has zero recorded errata and one scope deviation. Its explicit lower bound is a separate open Lean challenge. The verified capacity theorem establishes a strictly positive gap. [Comparison with the manuscripts](docs/ERRATA-AND-DEVIATIONS.md) · [Numerical supplement (PDF)](research/verification/quantitative_capacity_gap.pdf) · [Quantitative challenge](lean/verification/QuantitativeChallenge.lean)

The manuscript sources, detailed formalization notes, and attribution are available alongside the proofs. The attribution file records dependency notices, AI assistance, and the license status of the original material. [Main TeX](solution.tex) · [Supplement TeX](research/verification/quantitative_capacity_gap.tex) · [Lean guide](lean/README.md) · [Attribution and citation](ATTRIBUTION.md)
