# Finite-channel classical capacity in Lean

This project formalizes the mask and random-dilation channels of `nonadditive.tex`. It gives a positive margin per coordinate for the same pair at every pair of separate blocklengths. The random draw, Bell rate, flags, and channel dimensions appear in the frozen challenges. [Formal–informal correspondence](../PROOF-PATH.md#formal-informal-correspondence) · [Manuscript theorem in bits](CapacityGap/NonadditiveManuscript.lean) · [Every admissible form](verification/NonadditiveAdmissibleChallenge.lean) · [All-even rate challenge](verification/NonadditiveTypicalChallenge.lean) · [All-even gap challenge](verification/NonadditiveFormScalingChallenge.lean) · [Verification receipts](verification/nonadditive/sm-current/nonadditive-release-receipts.json)

## The statement

For one pair of finite Kraus channels $T,S$, the main challenge asks for both strict inequalities

$$
C(T)+C(S)\lt\chi(T\otimes S),\qquad C(T)+C(S)\lt C(T\otimes S).
$$

Here $C$ is the supremum of the normalized Holevo information of every positive tensor power, in bits. The block ensemble can contain entangled input states. The model represents a block of length $n+1$ by the index $n$. The Holevo–Schumacher–Westmoreland coding theorem supplies the operational interpretation outside this project. [Coding theorem](https://arxiv.org/abs/quant-ph/9611023) · [Main challenge](verification/MainChallenge.lean) · [Pinned channel model](https://github.com/JWang226/Holevo-Additivity-Gap/tree/635aa93eb3a2310b79fd5371e2ce311914ec5887)

For fixed $p$ with $\ln p\ge10^8$, one positive $\tau_p$ works at every sufficiently large even $m$. On a set of forms of probability at least $1-p/(p^2-1)-o(1)$, the one-use Bell rate exceeds the sum of the individual capacities by at least $m\tau_p/(2\ln2)$ bits. The same bound holds when the two blocklengths are chosen independently after the form. Along this family the capacity, Holevo and minimum-output-entropy gaps are linear in both joint register sizes. [Form-dependent rates](CapacityGap/NonadditiveTypicalClaim.lean) · [Probability and entropy shortfall](CapacityGap/NonadditiveTypical.lean) · [Extensive gaps](CapacityGap/NonadditiveScalingTypical.lean)

The numerical challenge from an earlier manuscript fixes $p=1209\cdot 2^{2886}+1$ and asks for explicit constants and a threshold. That separate challenge remains open. [Numerical challenge](verification/QuantitativeChallenge.lean)

## What the component proofs establish

| Manuscript step | Lean result and scope |
| --- | --- |
| Regularization for a fixed pair | A candidate one-use benchmark exceeds the sum of capacities exactly when a positive margin works for every pair of individual blocklengths. Excluding a sequence of growing charts and independently varying near-saturating block rates gives one finite witnessing pair, assuming admissible charts exist at unbounded sizes. [Operational.lean](CapacityGap/Operational.lean) · [Selection.lean](CapacityGap/Selection.lean) |
| Error bound in bits | Upper bounds on every block rate of two specified channels and a one-use joint lower bound imply the displayed quantitative excess. The finite-size inequality absorbs the error at the stated dimension threshold, yielding the numerical lower coefficient under those three physical rate estimates. [FiniteGap.lean](CapacityGap/FiniteGap.lean) · [FiniteError.lean](CapacityGap/FiniteError.lean) |
| Entangled inputs | A weighted sum of squared trace coefficients at any blocklength is bounded by a one-block doubled operator norm raised to that length. This theorem quantifies over every positive semidefinite input matrix of trace one. [Moment.lean](CapacityGap/Moment.lean) |
| Isotropic word count | A zero-sum row space isotropic for the ordered word form has two disjoint information sets. This bounds its Hamming weight enumerator for the whole interval $0\le z\le1$. Averaging a word phase over finite alternating forms and summing the surviving arrays gives the corresponding combinatorial moment bound. [Enumerator.lean](CapacityGap/Enumerator.lean) · [RandomForm.lean](CapacityGap/RandomForm.lean) |
| One choice of the form for every blocklength | At $m=2k^2$ the exceptional fraction is at most $(2k^2+1)/p^{2k^2}$. On its complement, every tilt in $[0,1]$, every tensor power and every trace-one positive input satisfy the radial moment bound whenever the physical matrices obey the stated Weyl laws. Its per-coordinate slack tends to zero. [RandomMoment.lean](CapacityGap/RandomMoment.lean) · [UniformRadial.lean](CapacityGap/UniformRadial.lean) |
| Mask entropy | The diagonal flag block of the mask channel is its Bernoulli mass times the conditional Kraus output. Trace orthogonality, Parseval, and a product change of measure turn a single spectral bound into a tilted von Neumann entropy bound at every blocklength. The Weyl coefficient action is explicit. [MaskAction.lean](CapacityGap/MaskAction.lean) · [MaskedPurity.lean](CapacityGap/MaskedPurity.lean) · [Tilt.lean](CapacityGap/Tilt.lean) |
| Mask and dilation channels | A public multiplier $a_i$ and hidden uniform $r_i\in\{0,\ldots,h-1\}$ give noise $a_i r_i$. Averaging the squared Fourier coefficient over $a_i$ yields $(p-h)/(h(p-1))$ at nonzero frequencies. This calculation and the tensor identity give the converse for the actual flagged dilation channel at every blocklength. [Sampler](CapacityGap/Dilation.lean) · [Fourier identity](CapacityGap/DilationMoment.lean) · [All-block converse](CapacityGap/DilationPowers.lean) |
| Bell encoding | The product channel output is diagonal in the same flagged Bell basis for every message. The label shift is uniform on a product of sets of size $h$ on the mask and $p$ elsewhere. Its measured information equals $m\lambda\log_2(p/h)$ bits and exceeds the sum of both separate regularized capacities on one finite pair. [Output probabilities](CapacityGap/NonadditiveReadout.lean) · [Measured separation](verification/NonadditiveMeasuredChallenge.lean) |
| Probability of admissibility | Among all alternating forms at each sufficiently large even size, the admissible fraction is at least $1-p/(p^2-1)-o(1)$. A principal extension supplies the single-weight moment on a set of the required size. Separate estimates bound failure of the mean radical and residual lists. [Probability](CapacityGap/NonadditiveAdmissibleProbability.lean) · [Frozen predicate](verification/NonadditiveAdmissibleChallenge.lean) |
| Uniform shortfall on that set | Changing the Bernoulli density preserves the Weyl weight used in the moment estimate. Completing masks costs at most $n\sqrt m$ coordinates in expectation over $n$ uses. These estimates yield a positive margin for every admissible form before selecting either input or blocklength. [Change of density](CapacityGap/NonadditiveSingleWeight.lean) · [Uniform contradiction](CapacityGap/NonadditiveFrameShortfall.lean) · [Physical rates](CapacityGap/NonadditiveAdmissibleRates.lean) |
| Minimum entropy and register sizes | Weyl covariance gives equality of the one-use Holevo gap and the drop in minimum output entropy. Data processing gives the input-dimensional upper bound. Both classical records appear in the full output dimension. [Entropy gap](CapacityGap/NonadditiveEntropy.lean) · [Input upper bound](CapacityGap/NonadditiveScalingDPI.lean) |
| Contact with the Bell benchmark | The specified tilt minimizes the binary relative entropy plus the half-log moment bound over every competing tilt. At that tilt the two ceiling terms sum exactly to the Bell rate. [Contact.lean](CapacityGap/Contact.lean) |
| Numerical certificate | Kernel modular arithmetic proves primality of the explicit $p$. Real inequalities bound the stated lower-bound coefficient and show the final pair of information inequalities is inconsistent. The step deriving those inequalities about an actual channel is separate. [Prime.lean](CapacityGap/Prime.lean) · [Budget.lean](CapacityGap/Budget.lean) |

The SM row proof follows the complete answer transcript of independent uniform rows on one quantum register. The revised finite-row inequality and the 1.022/1.696 contradiction in (9) are checked on the same build as the fixed-pair theorem. [Current certificate](verification/nonadditive/sm-current/receipts.json) [Row theorem](CapacityGap/SMRowQuery.lean) · [Physical contradiction](CapacityGap/SMPhysicalRows.lean) · [Fixed-pair theorem](CapacityGap/SMRowSeparation.lean)

## Earlier quantitative challenge

The earlier numerical supplement asks for the strict bound below for one fixed form $J$. Here $U(\lambda)$ is the optimized tilted moment bound in nats, $h=\lfloor\sqrt p\rfloor$, and $\delta=10^{-32}/(h(\ln p)^2)$.

$$
\forall n\ge1,\qquad
\frac{\ln2}{n}\chi(\mathcal P_J^{\otimes n})
   \le m\bigl(U(\lambda)-\delta\bigr).
$$

The strict entropy challenge chooses the alphabet, dimension, physical displacement family, and positive margin before quantifying over every tensor power and every joint density. It specifies each tensor displacement entrywise and computes the entropy of actual uniform-unitary channel outputs. The qualitative challenge asks for a positive margin of any size. [Strict shortfall statement](verification/StrictShortfallChallenge.lean)

For the qualitative proof, fix a prime with $L=\log p\ge 10^8$ and choose charts with $m=2g^2$. If every positive margin failed on a tail of these charts, each witness could choose its own positive blocklength and entangled input. The completed-core and enlarged-mask estimates use those same inputs. With $t=15/L$, the normalized word-entropy lower bound reaches 3.65 nats, the memory upper bound is 0.72 nats, and the eligible-row rejection is at most 0.004. Their incompatibility yields one positive margin on a tail of finite charts. The proof places that margin before every blocklength. These constants apply to the auxiliary information comparison. The numerical capacity bounds in the quantitative supplement require a separate proof. [Finite trial bound](CapacityGap/TrialRecovery.lean) · [Cofinal argument](CapacityGap/ShortfallLimit.lean) · [Fixed family and margin](CapacityGap/FixedShortfall.lean)

## Reproduce

Install [elan](https://github.com/leanprover/elan) and make its `lake` command available on `PATH`. From this directory run the following commands.

```sh
python3 scripts/bootstrap_model.py
lake exe cache get
lake build
verification/setup-tools.sh
python3 verification/check.py prime
python3 verification/check.py nonadditive-release --compiled
```

The bootstrap fetches one pinned source revision, includes its license notices, and applies two Lean 4.30 compatibility edits. An existing Git clone containing the revision can be passed with `--checkout`. The toolchain file and Lake manifest pin Lean and the mathlib dependencies. For an independent or adversarial submission, retain a trusted copy of the challenge sources, verifier, and hashes before evaluating the submission. The local receipts describe the macOS kernel runs. The separate Linux entry point uses upstream isolation. The separate command `python3 verification/check.py quantitative` returns nonzero until its numerical bounds are proved. The verifier can also test a supplied Lean module with `--candidate`. Run `python3 verification/check.py --help` for individual and grouped component checks. The verifier README describes the axiom allowlist, the challenge digests, the macOS run and the Linux sandbox entry point. [Comparator instructions](verification/README.md)
