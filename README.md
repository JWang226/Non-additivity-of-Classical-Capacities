# Classical capacity of quantum channels is extensively superadditive

## Verification results

The full manuscript suite was rerun on December 4, 2026, at [proof commit `54be0dc`](https://github.com/JWang226/Non-additivity-of-Classical-Capacities/commit/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030).

After the [one-time setup](#reproduce-the-checks), run these commands from `lean/`. With no flag, the script builds the proof in Lean and checks the axioms of all 24 manuscript declarations. Comparator also compares the declarations with the frozen statements and replays the proofs in Lean. The nanoda mode adds an independent kernel replay to that comparison.

| Check | Result | Reproduce locally |
| --- | --- | --- |
| Lean 4.30.0 | Build and axiom checks passed for all 24 statements. | `./verify.sh` |
| Comparator | **24/24** statements matched the frozen references and passed Lean kernel replay. | `./verify.sh --comparator` |
| nanoda | Independently accepted all 24 proofs. | `./verify.sh --nanoda` |

The [rerun receipt](lean/verification/manuscript/replay-54be0dc/result.json) lists each declaration. The [transcript](lean/verification/manuscript/replay-54be0dc/comparator.log) records both kernel verdicts. The earlier [verification receipt](lean/verification/manuscript/receipts.json) also records the rejection of a changed theorem statement and a proof containing `sorry`.

## Manuscript

This repository contains the Lean formalization of Jinzhao Wang’s manuscript. For any prime $p$ with $\ln p\ge336$ and every sufficiently large even $m$, a deterministic catalogue specifies two finite channels $P,Q$. A single Bell encoding and measurement achieves at least $C(P)+C(Q)+m/(2p)$ bits. The channels stay fixed as the two separate blocklengths vary independently. Each input has dimension $p^{m/2}$. [Theorem 1](lean/verification/CatalogueChallenge.lean) · [Bell measurement](lean/verification/BellRateChallenge.lean)

The same pair admits a code for one joint use with at least $C(P)+C(Q)+m/(2p)$ bits and exponentially vanishing maximal error as $m$ grows at fixed $p$. The code theorem constructs an encoder and decoder and bounds the Born-rule error for every message. [Corollary 2](lean/verification/BellCodeChallenge.lean) · [Error limit](lean/verification/ErrorLimitChallenge.lean)

The proof first establishes a uniform shortfall for every form in a high-probability set. It then uses the catalogue of all nonsingular alternating forms to specify a pair without sampling. The formalization uses regularized Holevo information in bits for $C$ and invokes the Holevo–Schumacher–Westmoreland theorem externally for its asymptotic coding interpretation. [Formal–informal correspondence](PROOF-PATH.md) · [Scope](docs/ERRATA-AND-DEVIATIONS.md)

## Reproduce the checks

Start from a fresh checkout. The Lean build needs Git, Python 3 and elan.

```sh
git clone https://github.com/JWang226/Non-additivity-of-Classical-Capacities.git
cd Non-additivity-of-Classical-Capacities
cd lean
python3 scripts/bootstrap_model.py
lake exe cache get
```

Run `./verify.sh` from this directory for the Lean build and axiom checks. For `--comparator`, first run `verification/setup-tools.sh`. On Linux, install Landrun as well. For `--nanoda`, also build the pinned nanoda binary with Cargo. Both flagged modes print the directory containing the run’s `result.json` and `comparator.log`. [Tool setup](lean/verification/README.md#run-comparator-and-nanoda)

For an exact replay from the historical proof commit, use the [commands shipped at `54be0dc`](https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc/lean/verification/README.md#run-comparator-and-nanoda).

[Frozen targets](lean/verification/check.py) · [Attribution](ATTRIBUTION.md)
