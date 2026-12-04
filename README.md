# Classical capacity of quantum channels is extensively superadditive

This repository contains the Lean 4 formalization of Jinzhao Wang’s finite-dimensional channel construction. A Bell measurement on one joint use of the mask and dilation channels yields mutual information above the sum of their individual capacities. Each individual capacity already allows coding over arbitrarily many uses. [Formal–informal correspondence](PROOF-PATH.md#formal-informal-correspondence)

The deterministic construction repeats a catalogue of small nonsingular alternating forms. Fix a prime $p$ with $\ln p\ge10^8$, and write $H_b$ for the number of coordinates in one complete catalogue of width $b$. At every even size $m\ge H_{p^{128}+1}^2$, the Bell rate exceeds the sum of the separately regularized capacities by at least $m/(2p^{12})$ bits. The same pair works for any two positive blocklengths. [Theorem S16](lean/CapacityGap/DeterministicRevisedSeparation.lean) · [Measured Bell rate and three gaps](lean/CapacityGap/RevisedCatalogueGaps.lean)

Corollary 2 gives a code for one use of that pair. Its message size in bits exceeds the sum of the two separate capacities by at least $m/(4p^{12})-\log_2 p$. A single encoder and decoder work for every message, with maximal error decreasing exponentially as $m$ grows at fixed $p$. [Operational theorem](lean/CapacityGap/RevisedOneShot.lean) · [Error exponent](lean/CapacityGap/OneShotError.lean) · [Fixed-prime limit](lean/CapacityGap/OneShotDecay.lean) · [Comparator and nanoda receipt](lean/verification/nonadditive/revised-catalogue/receipts.json)

The [fixed-pair theorem in bits](lean/CapacityGap/SMSeparationBits.lean) covers every pair of positive blocklengths. The admissible-form verification suite also checks the manuscript’s finite row-query inequality and the two bounds in (9) that force the strict gap. [Frozen statements and reproduction instructions](lean/verification/README.md#independent-row-queries-and-9)

## The theorem

There is one pair of finite Kraus channels $T,S$ satisfying

$$
C(T)+C(S) \lt \chi(T\otimes S) \le C(T\otimes S).
$$

Here $\chi$ is the one-use Holevo information in bits. Lean defines $C$ as the supremum of the normalized Holevo information over all positive tensor powers. The Holevo–Schumacher–Westmoreland coding theorem gives its operational interpretation. The sender can choose the two separate blocklengths independently, and each input can be entangled across all uses of its channel. The same pair of channels serves every choice of the two blocklengths. [Fixed-pair challenge](lean/verification/NonadditiveDilationChallenge.lean) · [All-even probability and rate challenge](lean/verification/NonadditiveTypicalChallenge.lean)

Fix a prime $p$ with $\ln p\ge 10^8$. At every sufficiently large even coordinate count $m$, every admissible form gives a successful pair, and a uniform alternating form is admissible with probability at least $1-p/(p^2-1)-o(1)$. The positive margin per coordinate depends only on $p$. The capacity gap and the one-use Holevo gap are each linear in the input and output qubit counts, $m\log_2 p$ and $m\log_2[2p(p-1)]$. For these same channels the Holevo gap equals the drop in minimum output entropy. The output count includes both classical records. [Rate proof](lean/CapacityGap/NonadditiveTypical.lean) · [Gap and dimension proof](lean/CapacityGap/NonadditiveScaling.lean)

| Result | Lean declaration and proof | Frozen Comparator statement |
| --- | --- | --- |
| Explicit capacity, one-use Holevo, and minimum-output-entropy gaps | [Three gaps for the same catalogue](lean/CapacityGap/RevisedCatalogueGaps.lean) | [Three-gap bound](lean/verification/RevisedGapsChallenge.lean) |
| Theorem S16 with gap $m/(2p^{12})$, including the measured Bell rate | [All blocklengths](lean/CapacityGap/DeterministicRevisedSeparation.lean) · [Bell measurement](lean/CapacityGap/RevisedCatalogueGaps.lean) | [Rates and dimensions](lean/verification/RevisedSeparationChallenge.lean) · [Measured gap](lean/verification/RevisedReadoutChallenge.lean) |
| Corollary 2, one joint use and vanishing maximal error | [One-shot code](lean/CapacityGap/RevisedOneShot.lean) · [Limit](lean/CapacityGap/OneShotDecay.lean) | [Code and error](lean/verification/RevisedOneShotChallenge.lean) · [Fixed-prime limit](lean/verification/RevisedDecayChallenge.lean) |
| Strict entropy shortfall at every blocklength | [Nonadditivity.fixedMaskEntropyShortfall](lean/CapacityGap/FixedShortfall.lean) | [Strict shortfall](lean/verification/StrictShortfallChallenge.lean) |
| Qualitative fixed-pair separation underlying Theorem 1 | [Nonadditivity.unassistedClassicalCapacitySeparation](lean/CapacityGap/CapacitySeparation.lean) | [Main theorem](lean/verification/MainChallenge.lean) |
| Explicit channels, Bell benchmark and independent blocklengths | [Nonadditivity.nonadditiveDilationSeparation](lean/CapacityGap/NonadditiveSeparation.lean) | [Physical pair](lean/verification/NonadditiveDilationChallenge.lean) |
| A specified Bell encoding and measurement beat both separate capacities combined | [Nonadditivity.nonadditiveMeasuredSeparation](lean/CapacityGap/NonadditiveMeasured.lean) | [Exact measured information](lean/verification/NonadditiveMeasuredChallenge.lean) |
| Strict margin for every admissible form and probability of that same set | [Nonadditivity.nonadditiveAdmissibleDilationSeparation](lean/CapacityGap/NonadditiveAdmissible.lean) | [Exact admissibility and rates](lean/verification/NonadditiveAdmissibleChallenge.lean) |
| SM Lemma S14 and the fixed-pair separation via (9) | [Independent row queries](lean/CapacityGap/SMRowQuery.lean) · [All-blocklength theorem](lean/CapacityGap/SMRowSeparation.lean) | [Row inequality in bits](lean/verification/SMCurrentRowChallenge.lean) · [Admissible-form rates](lean/verification/SMSeparationBitsChallenge.lean) |
| Uniform random form, every large even size and all entangled block inputs | [Nonadditivity.nonadditiveTypicalDilationSeparation](lean/CapacityGap/NonadditiveTypical.lean) | [Probability and rates](lean/verification/NonadditiveTypicalChallenge.lean) |
| Extensive capacity, Holevo and entropy gaps with both records counted | [Nonadditivity.nonadditiveExtensiveGaps](lean/CapacityGap/NonadditiveScaling.lean) | [Register sizes and gaps](lean/verification/NonadditiveScalingChallenge.lean) |
| All three gaps for each successful draw at every large even size | [Nonadditivity.nonadditiveTypicalExtensiveGaps](lean/CapacityGap/NonadditiveScalingTypical.lean) | [Form-specific gaps](lean/verification/NonadditiveFormScalingChallenge.lean) |

## Verification

The `sm-current` suite compares nine statements, including the end-to-end theorem and the revised bounds in (9). Under the saturation hypothesis, the same register would have a limsup below 1.022 and a liminf above 1.696 bits per coordinate. A dependency check traces that contradiction and the sharpened row estimate through the proof of the fixed-pair theorem. [Verification receipt](lean/verification/nonadditive/sm-current/receipts.json) · [Kernel transcript](lean/verification/nonadditive/sm-current/comparator.log) · [Proof dependencies](lean/verification/nonadditive/sm-current/proof-path.log)

The original eight-target Nonadditive suite covers the Bell readout, the probability of admissibility and the extensive gaps. The axiom allowlist contains `propext`, `Classical.choice`, and `Quot.sound`. [Eight-target replay on the admissible-form build](lean/verification/nonadditive/sm-current/nonadditive-release-receipts.json) · [Original certificate](lean/verification/nonadditive/admissible/receipts.json) · [Axiom checks](lean/FinalCheck.lean)

For the revised SM Lemma S9, Comparator, Lean and nanoda check the explicit spectral-bin width, convergence at vanishing defect, and the mean bin-match estimate for the eigenvalue pairs of the masked and restored states. [Lean proof](lean/CapacityGap/SMBinWidth.lean) · [Frozen challenge](lean/verification/SMBinWidthChallenge.lean) · [Receipt](lean/verification/nonadditive/sm-bin-width/receipts.json)

The earlier seven-target `sm-bits` run checks the independent-row inequality, the numerical contradiction and the fixed-pair theorem in the units of the Letter and SM. The same pair satisfies the entropy and rate bounds at every pair of positive blocklengths. [Bit-valued theorem](lean/CapacityGap/SMSeparationBits.lean) · [Two-kernel receipt](lean/verification/nonadditive/sm-bits/receipts.json) · [Transcript](lean/verification/nonadditive/sm-bits/comparator.log)

An earlier five-target Comparator run checked the SM’s independent-row proof of the fixed-pair theorem, including Lemma S14 and the numerical contradiction in (9). The proof of the physical separation uses the row transcript and its conditional entropy. Lean and nanoda replay the exported proofs. [Row-proof receipt](lean/verification/nonadditive/sm-rows/receipts.json) · [Kernel transcript](lean/verification/nonadditive/sm-rows/comparator.log) · [Proof dependencies](lean/verification/nonadditive/sm-rows/proof-path.log)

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

To compare the frozen statements and replay their proofs with Lean's kernel, run these commands in the same directory. On macOS the checker uses the included sandbox adapter. On Linux it requires the upstream Landrun executable on your path. [Linux setup and sandbox instructions](lean/verification/README.md#trusted-inputs-and-sandbox)

```sh
verification/setup-tools.sh
python3 verification/check.py revised-catalogue --compiled
python3 verification/check.py nonadditive-release --compiled
```

### Comparator with nanoda

To run Comparator with both kernels, build the pinned version of nanoda with Rust and Cargo. Run these commands from `lean/` after building the project and running `verification/setup-tools.sh`. [Pinned nanoda source](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929)

```sh
git clone https://github.com/ammkrn/nanoda_lib.git .lake/verification/tools/nanoda
git -C .lake/verification/tools/nanoda checkout --detach 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
cargo build --release --locked --manifest-path .lake/verification/tools/nanoda/Cargo.toml
export PATH="$PWD/.lake/verification/tools/nanoda/target/release:$PATH"
python3 verification/check.py revised-catalogue --compiled --nanoda
python3 verification/check.py deterministic-blocks --compiled --nanoda
python3 verification/check.py nonadditive-release --compiled --nanoda
python3 verification/check.py sm-bits --compiled --nanoda
python3 verification/check.py sm-bin-width --compiled --nanoda
python3 verification/check.py sm-reported-bits --compiled --nanoda
python3 verification/check.py sm-current --compiled --nanoda
lake env lean verification/SMRowPath.lean
```

With `--nanoda`, Comparator sends the exported proof and its dependencies to nanoda and replays them in Lean. A successful run prints both `Nanoda kernel accepts the solution` and `Lean default kernel accepts the solution`.

## Errata and deviations

The earlier admissible-form theorem applies to every form satisfying the three analytic conditions. The proof uses the Weyl moment at the channel weight, the Bernoulli mean of the radical dimension, and the stated Schur-complement list bound. The same form and both Kraus maps precede the choice of input or blocklength. The earlier manuscript's explicit numerical margin is a separate open challenge. [Admissibility specification](lean/CapacityGap/NonadditiveAdmissibleClaim.lean) · [Proof and scope](docs/ERRATA-AND-DEVIATIONS.md)

[Lean guide](lean/README.md) · [Attribution and citation](ATTRIBUTION.md)
