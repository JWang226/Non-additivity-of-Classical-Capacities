# Classical capacity of quantum channels is extensively superadditive

## Verification results

The full manuscript suite was rerun on December 4, 2026, at [proof commit `54be0dc`](https://github.com/JWang226/Non-additivity-of-Classical-Capacities/commit/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030).

| Check | Result |
| --- | --- |
| Comparator | **24/24** submitted statements matched their frozen counterparts. Exit code `0`. |
| Lean 4.30.0 default kernel | Accepted the proofs for all 24 statements. |
| nanoda kernel | Independently accepted the proofs for all 24 statements. |

The [rerun receipt](lean/verification/manuscript/replay-54be0dc/result.json) lists each declaration. The [transcript](lean/verification/manuscript/replay-54be0dc/comparator.log) records both kernel verdicts. The earlier [verification receipt](lean/verification/manuscript/receipts.json) also records the rejection of a changed theorem statement and a proof containing `sorry`.

## Manuscript

This repository contains the Lean formalization of Jinzhao Wang’s manuscript. For any prime $p$ with $\ln p\ge336$ and every sufficiently large even $m$, a deterministic catalogue specifies two finite channels $P,Q$. A single Bell encoding and measurement achieves at least $C(P)+C(Q)+m/(2p)$ bits. The channels stay fixed as the two separate blocklengths vary independently. Each input has dimension $p^{m/2}$. [Theorem 1](lean/verification/CatalogueChallenge.lean) · [Bell measurement](lean/verification/BellRateChallenge.lean)

The same pair admits a code for one joint use with at least $C(P)+C(Q)+m/(2p)$ bits and exponentially vanishing maximal error as $m$ grows at fixed $p$. The code theorem constructs an encoder and decoder and bounds the Born-rule error for every message. [Corollary 2](lean/verification/BellCodeChallenge.lean) · [Error limit](lean/verification/ErrorLimitChallenge.lean)

The proof first establishes a uniform shortfall for every form in a high-probability set. It then uses the catalogue of all nonsingular alternating forms to specify a pair without sampling. The formalization uses regularized Holevo information in bits for $C$ and invokes the Holevo–Schumacher–Westmoreland theorem externally for its asymptotic coding interpretation. [Formal–informal correspondence](PROOF-PATH.md) · [Scope](docs/ERRATA-AND-DEVIATIONS.md)

## Reproduce the checks

The project pins Lean 4.30.0, mathlib, Lean-QIT and a finite-channel model. From this repository, with Git, Python and elan installed, run

```sh
cd lean
python3 scripts/bootstrap_model.py
lake exe cache get
lake build +CapacityGap
lake env lean FinalCheck.lean
```

After installing the pinned Comparator and nanoda tools as described in the [verification guide](lean/verification/README.md), run the full suite from `lean/`.

```sh
python3 verification/check.py manuscript --compiled --nanoda
```

[Frozen targets](lean/verification/check.py) · [Attribution](ATTRIBUTION.md)
