# Classical capacity of quantum channels is extensively superadditive

## Verification results

The full manuscript suite was rerun on December 4, 2026, at [proof commit `54be0dc`](https://github.com/JWang226/Non-additivity-of-Classical-Capacities/commit/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030).

After the [one-time setup](#reproduce-the-checks), run these commands from `lean/`. The nanoda command runs all three checks in one invocation.

| Check | Result | Reproduce locally |
| --- | --- | --- |
| Comparator | **24/24** submitted statements matched their frozen counterparts. Exit code `0`. | `python3 verification/check.py manuscript --compiled` |
| Lean 4.30.0 default kernel | Accepted all 24. Look for `Lean default kernel accepts the solution`. | `python3 verification/check.py manuscript --compiled` |
| nanoda kernel | Independently accepted all 24. Look for `Nanoda kernel accepts the solution`. | `python3 verification/check.py manuscript --compiled --nanoda` |

The [rerun receipt](lean/verification/manuscript/replay-54be0dc/result.json) lists each declaration. The [transcript](lean/verification/manuscript/replay-54be0dc/comparator.log) records both kernel verdicts. The earlier [verification receipt](lean/verification/manuscript/receipts.json) also records the rejection of a changed theorem statement and a proof containing `sorry`.

## Manuscript

This repository contains the Lean formalization of Jinzhao Wang’s manuscript. For any prime $p$ with $\ln p\ge336$ and every sufficiently large even $m$, a deterministic catalogue specifies two finite channels $P,Q$. A single Bell encoding and measurement achieves at least $C(P)+C(Q)+m/(2p)$ bits. The channels stay fixed as the two separate blocklengths vary independently. Each input has dimension $p^{m/2}$. [Theorem 1](lean/verification/CatalogueChallenge.lean) · [Bell measurement](lean/verification/BellRateChallenge.lean)

The same pair admits a code for one joint use with at least $C(P)+C(Q)+m/(2p)$ bits and exponentially vanishing maximal error as $m$ grows at fixed $p$. The code theorem constructs an encoder and decoder and bounds the Born-rule error for every message. [Corollary 2](lean/verification/BellCodeChallenge.lean) · [Error limit](lean/verification/ErrorLimitChallenge.lean)

The proof first establishes a uniform shortfall for every form in a high-probability set. It then uses the catalogue of all nonsingular alternating forms to specify a pair without sampling. The formalization uses regularized Holevo information in bits for $C$ and invokes the Holevo–Schumacher–Westmoreland theorem externally for its asymptotic coding interpretation. [Formal–informal correspondence](PROOF-PATH.md) · [Scope](docs/ERRATA-AND-DEVIATIONS.md)

## Reproduce the checks

To replay the recorded run, start from a fresh checkout of the proof commit. You need Git, Python 3 and elan for the Lean build, plus Cargo for nanoda.

```sh
git clone https://github.com/JWang226/Non-additivity-of-Classical-Capacities.git
cd Non-additivity-of-Classical-Capacities
git checkout --detach 54be0dc0b45f0da5f79af0d0aaecb7c20c10c030
cd lean
python3 scripts/bootstrap_model.py
lake exe cache get
lake build +CapacityGap
lake env lean FinalCheck.lean
```

In the same shell, follow the [verification tool setup](lean/verification/README.md#run-comparator-and-nanoda) to install the pinned binaries and add nanoda to your `PATH`. On Linux, install Landrun as well. The checker prints its run directory, where `result.json` lists the compared statements and kernel verdicts and `comparator.log` contains the transcript.

[Frozen targets](lean/verification/check.py) · [Attribution](ATTRIBUTION.md)
