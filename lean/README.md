# Finite-channel classical capacity in Lean

Comparator accepted both the strict entropy shortfall and the resulting capacity separation for one fixed pair of finite Kraus channels. The main theorem compares the regularized individual Holevo capacities with both the one-use joint Holevo information and the regularized joint capacity. The quantitative supplement's explicit alphabet, dimension threshold and numerical gap bounds have a separate open challenge. [All-block entropy proof](CapacityGap/FixedShortfall.lean) · [Capacity proof](CapacityGap/CapacitySeparation.lean) · [Verification receipts](verification/strict-receipts.json)

## The statement

For one pair of finite Kraus channels $T,S$, the main challenge asks for both strict inequalities

$$
C(T)+C(S)\lt\chi(T\otimes S),\qquad C(T)+C(S)\lt C(T\otimes S).
$$

Here $C$ is the supremum of the normalized Holevo information of every positive tensor power, in bits. The block ensemble can contain entangled input states. The model represents a block of length $n+1$ by the index $n$. The Holevo–Schumacher–Westmoreland coding theorem supplies the operational interpretation outside this project. [Coding theorem](https://arxiv.org/abs/quant-ph/9611023) · [Main challenge](verification/MainChallenge.lean) · [Pinned channel model](https://github.com/JWang226/Holevo-Additivity-Gap/tree/635aa93eb3a2310b79fd5371e2ce311914ec5887)

The quantitative challenge fixes $p=1209\cdot 2^{2886}+1$. For every even $m\ge\exp(512p)$ it asks for channels of input dimension $p^{m/2}$ with a one-use excess greater than $2.11\times10^{-475}m$ bits and a regularized excess below $362.03m$ bits. The witness in both inequalities must be the same pair. The supplement also makes a probability claim about drawing that pair from a particular ensemble of forms. The quantitative challenge covers the existential consequence. [Quantitative challenge](verification/QuantitativeChallenge.lean)

## What the component proofs establish

| Manuscript step | Lean result and scope |
| --- | --- |
| Regularization for a fixed pair | A candidate one-use benchmark exceeds the sum of capacities exactly when a positive margin works for every pair of individual blocklengths. Excluding a sequence of growing charts and independently varying near-saturating block rates gives one finite witnessing pair, assuming admissible charts exist at unbounded sizes. [Operational.lean](CapacityGap/Operational.lean) · [Selection.lean](CapacityGap/Selection.lean) |
| Error bound in bits | Upper bounds on every block rate of two specified channels and a one-use joint lower bound imply the displayed quantitative excess. The finite-size inequality absorbs the error at the stated dimension threshold, yielding the numerical lower coefficient under those three physical rate estimates. [FiniteGap.lean](CapacityGap/FiniteGap.lean) · [FiniteError.lean](CapacityGap/FiniteError.lean) |
| Entangled inputs | A weighted sum of squared trace coefficients at any blocklength is bounded by a one-block doubled operator norm raised to that length. This theorem quantifies over every positive semidefinite input matrix of trace one. [Moment.lean](CapacityGap/Moment.lean) |
| Isotropic word count | A zero-sum row space isotropic for the ordered word form has two disjoint information sets. This bounds its Hamming weight enumerator for the whole interval $0\le z\le1$. Averaging a word phase over finite alternating forms and summing the surviving arrays gives the corresponding combinatorial moment bound. [Enumerator.lean](CapacityGap/Enumerator.lean) · [RandomForm.lean](CapacityGap/RandomForm.lean) |
| One choice of the form for every blocklength | At $m=2k^2$ the exceptional fraction is at most $(2k^2+1)/p^{2k^2}$. On its complement, every tilt in $[0,1]$, every tensor power and every trace-one positive input satisfy the radial moment bound whenever the physical matrices obey the stated Weyl laws. Its per-coordinate slack tends to zero. [RandomMoment.lean](CapacityGap/RandomMoment.lean) · [UniformRadial.lean](CapacityGap/UniformRadial.lean) |
| Mask entropy | The diagonal flag block of the mask channel is its Bernoulli mass times the conditional Kraus output. Trace orthogonality, Parseval, and a product change of measure turn a single spectral bound into a tilted von Neumann entropy bound at every blocklength. The Weyl coefficient action is explicit. [MaskAction.lean](CapacityGap/MaskAction.lean) · [MaskedPurity.lean](CapacityGap/MaskedPurity.lean) · [Tilt.lean](CapacityGap/Tilt.lean) |
| Flagged channels and Bell labels | The mask and uniform-subset samplers produce finite Kraus channels from a supplied displacement family. The project derives their flag-block rule, the projective label shift, and the expected log-support deficit. Given the specified common diagonalization, an actual finite input ensemble realizes the Holevo lower bound. [Flagged.lean](CapacityGap/Flagged.lean) · [Bell.lean](CapacityGap/Bell.lean) · [BellReadout.lean](CapacityGap/BellReadout.lean) |
| Uniform-subset noise | Averaging the squared Fourier coefficient over all reported subsets of size $h$ gives $(p-h)/(h(p-1))$ for every nonzero frequency. For independent lists the multiplier is its Hamming-weight power, giving the mean normalized purity when the conditional outputs have the specified Fourier action. [ListMoment.lean](CapacityGap/ListMoment.lean) |
| Contact with the Bell benchmark | The specified tilt minimizes the binary relative entropy plus the half-log moment bound over every competing tilt. At that tilt the two ceiling terms sum exactly to the Bell rate. [Contact.lean](CapacityGap/Contact.lean) |
| Numerical certificate | Kernel modular arithmetic proves primality of the explicit $p$. Real inequalities bound the stated lower-bound coefficient and show the final pair of information inequalities is inconsistent. The step deriving those inequalities about an actual channel is separate. [Prime.lean](CapacityGap/Prime.lean) · [Budget.lean](CapacityGap/Budget.lean) |

## Uniform shortfall and quantitative scope

For the supplement, the first channel needs the strict bound below for one fixed form $J$. Here $U(\lambda)$ is the optimized tilted moment bound in nats, $h=\lfloor\sqrt p\rfloor$, and $\delta=10^{-32}/(h(\ln p)^2)$.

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
python3 verification/check.py strict
python3 verification/check.py main
```

The bootstrap fetches one pinned source revision, includes its license notices, and applies two Lean 4.30 compatibility edits. An existing Git clone containing the revision can be passed with `--checkout`. The toolchain file and Lake manifest pin Lean and the mathlib dependencies. For an independent or adversarial submission, retain a trusted copy of the challenge sources, verifier, and hashes before evaluating the submission. The local receipts describe the macOS kernel runs. The separate Linux entry point uses upstream isolation. The separate command `python3 verification/check.py quantitative` returns nonzero until its numerical bounds are proved. The verifier can also test a supplied Lean module with `--candidate`. Run `python3 verification/check.py --help` for individual and grouped component checks. The verifier README describes the axiom allowlist, the challenge digests, the macOS run and the Linux sandbox entry point. [Comparator instructions](verification/README.md)
