# Errata and deviations

## Nonadditive manuscript

The frozen Nonadditive statements specify the manuscript's two physical channels, including the retained-coordinate flag, the multiplier flag, the hidden interval index, and complex conjugation on the second channel. At fixed prime they give a strict entropy shortfall for the same finite pair at all blocklengths, the probability bound at each sufficiently large even size, and extensive gaps in both register sizes. The archived receipt identifies the earlier TeX snapshot used for that run. The correspondence identifies the current manuscript by SHA-256 and maps its numbered results to the checked declarations. [Formal–informal correspondence](../PROOF-PATH.md#formal-informal-correspondence) · [Admissible-form rate statement](../lean/verification/NonadditiveAdmissibleChallenge.lean) · [Extensive-gap statement](../lean/verification/NonadditiveFormScalingChallenge.lean) · [Receipts](../lean/verification/nonadditive/admissible/receipts.json)

1. **Admissible forms.** The exact quantitative theorem counts the forms satisfying nonsingularity and the manuscript's three estimates and proves the uniform rate bound for every member of that set. The proof of the probability bound transfers the Weyl moment from square extensions and intersects it with the mean-radical and list events. The deterministic shortfall proof works directly on the prescribed form. [Public specification](../lean/CapacityGap/NonadditiveAdmissibleClaim.lean) · [Probability](../lean/CapacityGap/NonadditiveAdmissibleProbability.lean) · [All admissible forms](../lean/CapacityGap/NonadditiveAdmissible.lean)
2. **Proof of the margin.** The SM row proof uses $t=15/\ln p$ and derives a lower limit above 1.696 bits per coordinate and an upper limit below 1.022 bits on the same normalized information. Lean obtains a full-rank witness by entropy continuity at the chosen blocklength. It bounds the probability of an irregular block using an already proved estimate for a smaller set of regular masks. The earlier Nonadditive certificate used adaptive queries and a different entropy budget. [Independent-row proof](../lean/CapacityGap/SMRowQuery.lean) · [Physical contradiction](../lean/CapacityGap/SMPhysicalRows.lean) · [Uniform margin](../lean/CapacityGap/SMRowShortfall.lean) · [Earlier proof](../lean/CapacityGap/NonadditiveFrameShortfall.lean)
3. **Operational interpretation and supplementary results.** Lean defines capacity as regularized Holevo information in bits. HSW supplies its asymptotic operational interpretation outside this development. Corollary 2 directly constructs a single-use code and bounds its Born-rule error for each individual message. [One-shot proof](../lean/CapacityGap/RevisedOneShot.lean) The general purity-bound barrier in SM S3, the two-use code of Proposition S15 and the commuting-coordinate example are outside the frozen separation targets. Lean contains a related optimal-tilt inequality and the equality of the leading bounds at the chosen mask density. [Frozen statements](../lean/verification/README.md) · [Scalar tilt and Bell rate](../lean/CapacityGap/Contact.lean)

## Earlier manuscripts

The following release record covers the two earlier manuscripts, identified by their SHA-256 prefixes. An erratum is a confirmed false assertion in print. Differences in proof, formulation or scope count as deviations, once per numbered entry. The earlier frozen capacity and entropy statements retain their original hashes. [Historical receipts](../lean/verification/strict-receipts.json)

| Source in this release | Errata | Deviations |
| --- | ---: | ---: |
| *Nonadditivity of the unassisted classical capacity of quantum channels* (`7f67d95e65d4`) | 0 | 4 |
| *Quantifying the nonadditivity of classical capacity* (`846a95a2eabc`) | 0 | 1 |
| **Total** | **0** | **5** |

## Main manuscript

### Errata

None.

### Deviations

1. **Introduction, Theorem 1 and `eq:hsw`.** The paper uses the coding theorem to identify unassisted classical capacity with the regularized Holevo quantity. Lean defines `FiniteQuantumChannel.regularizedHolevo` by that supremum in bits. The index $n$ represents $n+1$ actual channel uses, so every positive blocklength contributes. Both inequalities in `Nonadditivity.unassistedClassicalCapacitySeparation` concern the same two finite Kraus channels. Their operational interpretation uses the coding theorem cited in the paper. [Definition](https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/RegularizedHolevo.lean) · [Main statement](../lean/verification/MainChallenge.lean)
2. **Proof of the separation, `sec:finish`.** The paper takes a limit over even coordinate counts $m$. Lean's `FixedShortfall.charts` selects forms along $m=2g^2$ for positive integers $g$. This unbounded sequence suffices to obtain one finite pair. On the selected form one positive entropy margin holds for every positive blocklength and every density matrix on that block. [Chart dimensions](../lean/CapacityGap/LocalChart.lean) · [Chart selection](../lean/CapacityGap/FixedShortfall.lean) · [All-blocklength statement](../lean/verification/StrictShortfallChallenge.lean)
3. **Linear tests on a quantum register and proof of the separation, `sec:record` and `sec:finish`.** The paper adds coordinates with probability $t=100/L$, where $L=\ln p$, and derives incompatible information bounds of at most one and more than seven nats per coordinate in the limit. The formal proof uses $t=15/L$. The word, memory and error bounds in `ShortfallBudget.limits` yield the contradiction in `ShortfallLimit.excluded`. These constants prove the qualitative strict inequality of Theorem 1. [Budget estimates](../lean/CapacityGap/ShortfallBudget.lean) · [Limiting contradiction](../lean/CapacityGap/ShortfallLimit.lean)
4. **List recovery and information in the quantum register, `sec:parities`.** The manuscript draws a high-entropy row uniformly at a query node. The Lean proof selects a high-entropy row with controlled posterior error and proceeds by induction on the remaining set of words. Each nonconstant parity question lowers the affine rank. Both arguments bound the information needed to recover the same word. [Row selection](../lean/CapacityGap/PosteriorRows.lean) · [Tree bound](../lean/CapacityGap/TreeBudget.lean) · [Recovery inequality](../lean/CapacityGap/TreeRecovery.lean)

## Quantitative supplement

### Errata

None.

### Deviations

1. **Statement and normalization, `eq:gap` and `eq:joint`, and Joint capacity and a numerical example.** The supplement bounds the Bell-ensemble rate and the joint capacity on an event of probability greater than $1/2$ for a uniformly sampled alternating form. The open Lean statement `Nonadditivity.quantitativeCapacitySeparation` asks for a finite existential consequence at $p=1209\cdot 2^{2886}+1$. For every even $m\ge\exp(512p)$, it requires one pair with input dimensions $p^{m/2}$, one-use joint Holevo excess above $2.11\times 10^{-475}m$ bits and regularized joint capacity excess below $362.03m$ bits. Both excesses subtract the sum of the individual regularized capacities. [Numerical statement](../lean/verification/QuantitativeChallenge.lean)

## Proof route and scope

The formal proof lets a hypothetical failure select its own blocklength and input state along the growing sequence of forms. Ruling out that sequence supplies a single finite form with a uniform shortfall. The final proof chooses a form whose second-channel error is smaller than that margin and applies the one-use Bell lower bound on the same pair. Theorem 1 leaves the size of that positive gap existential. [Uniform shortfall](../lean/CapacityGap/ShortfallLimit.lean) · [Capacity proof](../lean/CapacityGap/CapacitySeparation.lean)

## Sources used as references

The operational interpretation follows Holevo, *IEEE Transactions on Information Theory* **44** (1998), 269–273, and Schumacher and Westmoreland, *Physical Review A* **56** (1997), 131–138. The counts above cover the two historical manuscripts.
