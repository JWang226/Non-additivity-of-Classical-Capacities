# Proof path for classical-capacity nonadditivity

The main theorem gives two finite quantum channels $T$ and $S$ whose one-use joint Holevo information already exceeds the sum of their individual regularized Holevo capacities. In bits, the conclusion is

$$
C(T)+C(S)\lt\chi(T\otimes S)\le C(T\otimes S).
$$

Here $C(T)=\sup_{N\ge1}\chi(T^{\otimes N})/N$. The Lean model forms each tensor power from the channel’s Kraus matrices and proves that the normalized Holevo quantities converge to this supremum. The Holevo–Schumacher–Westmoreland coding theorem supplies the operational interpretation outside this formalization. Declaration names below are relative to the `Nonadditivity` namespace. [Frozen main theorem](lean/verification/MainChallenge.lean) · [Regularized Holevo definition](https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/RegularizedHolevo.lean#L129) · [Rate limit](https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/HolevoRateLimit.lean#L121)

## 1. Choose one displacement family

Fix a prime $p$ with $\ln p\ge10^8$, set $h=\lfloor\sqrt p\rfloor$, and consider the sizes $m=2g^2$. For each positive $g$, `CommonForm.fixed_chart` chooses a nonsingular alternating form and Weyl matrices in dimension $d=p^{m/2}$. One choice gives three things at once. Every coordinate mask extends to a nonsingular core by adding fewer than $2g$ coordinates. The resulting Schur complements satisfy the list-recovery estimate. A weighted sum of squared Weyl coefficients obeys a bound for every tensor power and every joint input density matrix. `LocalChart.select` collects these properties for the rest of the proof. [Prime and parameters](lean/CapacityGap/QualitativeParameters.lean) · [Common form](lean/CapacityGap/CommonForm.lean#L228) · [Chart selection](lean/CapacityGap/LocalChart.lean#L155)

## 2. Put both channels on that family

The mask channel $T$ reports a Bernoulli mask. Each coordinate is retained with probability $\lambda$, in which case its displacement is zero. At every other coordinate it draws a uniform displacement. The list channel $S$ reports an independently drawn uniform $h$-element subset at each coordinate, draws a hidden uniform symbol from each subset, and applies the complex conjugate of the corresponding displacement. Both channels use `ChartPresentation.unitaries` from the same chart. [Mask channel](lean/CapacityGap/Flagged.lean#L177) · [List channel](lean/CapacityGap/SubsetCapacity.lean#L155) · [Physical unitaries](lean/CapacityGap/ChartPresentation.lean#L63)

## 3. State the all-blocklength estimate

For $N$ uses, write $T_b(\rho)$ for the output conditional on mask $b$ and $S_{\rm vN}$ for entropy in nats. Define

$$
u=\frac{p-h}{h(p-1)},\qquad
\lambda=\frac{p-h}{p+h^2-2h},\qquad
V=\tfrac12\ln(1+(p-1)u^2),\qquad B=\lambda\ln(p/h)-V .
$$

`fixedMaskEntropyShortfall` chooses $p,m$, the one-use unitaries, and $\varepsilon>0$ **before** quantifying over every $N\ge1$ and every density matrix $\rho$ on the entire $N$-use input. It proves

$$
\mathbb E_b\!\left[\ln(d^N)-S_{\rm vN}(T_b(\rho))\right]\le Nm(B-\varepsilon).
$$

Lean writes $N=n+1$. The theorem requires each block unitary to agree entry by entry with the tensor product of the chosen one-use unitaries. This is where the statement admits entanglement across arbitrarily many uses of one fixed device. [Frozen entropy theorem](lean/verification/StrictShortfallChallenge.lean) · [Tensor-product identity and witness](lean/CapacityGap/ChartPresentation.lean#L159)

## 4. Exclude states approaching the threshold

Suppose the positive margin in step 3 fails along the family of chart sizes. `LocalChart.cofinal_witness` then produces chart indices tending to infinity, each with an offending input at some positive blocklength $N_i$. The sequence $N_i$ can grow arbitrarily fast. At each such finite blocklength, entropy continuity allows the proof to use a full-rank offending state. `LocalChart.physical_tests` constructs tests from these same inputs whose mean rejection tends to zero. [Failure witnesses and physical tests](lean/CapacityGap/LocalChart.lean#L234)

On a completed core, expand the square root of the masked state in residual Weyl matrices. The coefficients give a classical word and a quantum memory. `PhysicalRecord.bounds` proves two estimates for **one coefficient ensemble**. The entropy gain on erasing the residual information is at most the word entropy, and the Holevo information of the coefficients is at most twice the memory entropy. `PerMaskRecovery.per_mask` uses list recovery and the physical tests to lower-bound the information that this memory must carry. [Square-root expansion and ensemble bounds](lean/CapacityGap/PhysicalRecord.lean#L42) · [Recovery estimate](lean/CapacityGap/PerMaskRecovery.lean#L34)

`TrialRecovery.bound` combines those estimates after retaining additional coordinates independently with probability $15/\ln p$. The expected fraction of exceptional blocks is at most $(10^6+10^4(\ln p)^2)/m$ for $g\ge1000$, uniformly in $N_i$. As $m$ grows at fixed $p$, the errors become small enough that the normalized word lower bound is at least $3.65$ and the memory upper bound at most $0.72$. Even after dividing the word bound by three and deducting the recovery errors, it exceeds the memory upper bound. `MemoryBudget.impossible` checks this last inequality. [Finite-trial bound](lean/CapacityGap/TrialRecovery.lean#L12) · [Exceptional fraction](lean/CapacityGap/PhysicalExceptional.lean#L75) · [Numerical comparison](lean/CapacityGap/MemoryBudget.lean#L46)

Consequently `ShortfallLimit.uniform` gives one $\varepsilon>0$ that works for every sufficiently large chart index and **all** positive blocklengths at each such index. `FixedShortfall.charts` supplies this fact to both public theorems. [Uniformity argument](lean/CapacityGap/ShortfallLimit.lean#L72) · [Strict entropy proof](lean/CapacityGap/FixedShortfall.lean#L34)

## 5. Select one finite pair and compare its rates

The main proof chooses a single chart index at which step 4 holds and the radial error $\eta$ is at most $\varepsilon/2$. It then applies three estimates to that chart. The rates in this table use nats. [Selection and assembly](lean/CapacityGap/CapacitySeparation.lean#L18)

| Channel | Estimate | Lean theorem |
| --- | --- | --- |
| Mask channel, every $N\ge1$ | $\chi(T^{\otimes N})/N\le m(B-\varepsilon)$ | [MaskCapacity.all_rates](lean/CapacityGap/MaskCapacity.lean#L73) |
| List channel, every $N\ge1$ | $\chi(S^{\otimes N})/N\le m(V+\eta)$ | [SubsetCapacity.chart_all_powers](lean/CapacityGap/SubsetPowers.lean#L142) |
| Joint channel, one use | $\chi(T\otimes S)\ge m\lambda\ln(p/h)$ | [PhysicalBell.chart](lean/CapacityGap/PhysicalBell.lean#L62) |

For the joint estimate, a uniform ensemble of displaced Bell states gives a classical readout in a fixed Bell basis. The two individual estimates apply to each channel’s supremum over positive tensor powers. Since $B+V=\lambda\ln(p/h)$, the one-use joint excess is at least $m\varepsilon/(2\ln2)>0$ bits. `ActualPair.separate` obtains the regularized joint inequality from the same pair using $\chi(T\otimes S)\le C(T\otimes S)$. [Bell readout](lean/CapacityGap/BellReadout.lean#L244) · [Gap conversion](lean/CapacityGap/FiniteGap.lean#L37) · [Fixed-pair comparison](lean/CapacityGap/ActualPair.lean#L27)

## What Comparator checked

Comparator accepted both frozen qualitative statements and replayed their proofs in Lean’s default kernel with the allowed axioms `propext`, `Classical.choice`, and `Quot.sound`. The receipts identify each submission and distinguish source builds from compiled snapshots. [Verification instructions](lean/verification/README.md) · [Receipts](lean/verification/strict-receipts.json)

The proof establishes a positive margin and the existence of a sufficiently large finite dimension. Their values are existential. A separate numerical challenge specifies $p=1209\cdot2^{2886}+1$, an explicit dimension threshold, and numerical lower and upper bounds. Its recorded status is **unproved**. [Quantitative statement](lean/verification/QuantitativeChallenge.lean) · [Recorded outcomes](lean/verification/strict-receipts.json)
