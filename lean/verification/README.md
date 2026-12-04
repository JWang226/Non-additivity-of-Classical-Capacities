# Verification with Comparator and nanoda

The replay and manifests for the explicit family are in [nonadditive/deterministic](nonadditive/deterministic). The [admissible-form suite](nonadditive/sm-current) covers the earlier construction. Earlier receipts and transcripts retain the declaration names and hashes recorded by the verifiers at the time.

The Nonadditive suite checks the physically specified mask and dilation channels, the classical information of the Bell measurement, the probability of a successful draw at every sufficiently large even size, the uniform shortfall at independent blocklengths, and the three extensive gaps. The six Nonadditive challenges import the pinned quantum model and mathlib. Each spells out the expected channel law and register types independently of the submitted proof modules. The two original frozen theorem statements retain their earlier hashes. [Nonadditive receipts and transcripts](nonadditive/admissible/receipts.json) · [Frozen statement digests](frozen.sha256) · [Historical end-to-end receipts](strict-receipts.json)

The earlier release's compiled strict and capacity runs were `strict-5ibwqof4` and `main-d4qslke5`. Its source-mode builds and terminal logs are archived separately. [Earlier transcripts](strict-transcripts.tar.gz) · [Earlier two-kernel receipts](nanoda/receipts.json)

Run these commands from the Lean project directory after preparing the quantum model and the mathlib cache as described in the project README.

```sh
verification/setup-tools.sh
lake build
python3 verification/check.py prime
python3 verification/check.py prime --control weak
python3 verification/check.py prime --control sorry
python3 verification/check.py tilt --control reference
```

Each run creates a fresh Lake project under `.lake/verification/runs`, normally copies the proof sources into it, builds and exports the challenge first, and invokes the upstream comparator with an explicit list of theorem names. The success condition includes statement comparison, a transitive axiom check, and replay in Lean’s kernel. The optional `--compiled` mode submits a snapshot of the production library produced by `lake build`. The comparison, axiom checks and kernel replay are identical in both modes. Source mode elaborates the submitted Lean sources in the sandbox. Compiled mode checks the exported proof closure from the supplied project oleans. Correspondence of that binary submission to a particular source revision depends on its preceding Lake build. Each receipt identifies the mode. For compiled snapshots the library digest combines the names and SHA-256 hashes of the staged project oleans, in sorted order. The only allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`. Each run retains its config, submitted solution, challenge, and full `comparator.log` in the printed directory.

Each compiled Nonadditive run saves the sorted SHA-256 manifests of the working proof sources and the binary files actually staged for checking. Each line has the file hash, two spaces and the relative path. The receipt records the hash of each manifest. From `lean/`, run `shasum -a 256 -c verification/nonadditive/sm-current/proof-sources.sha256` to check the sources against the current receipt. [Proof sources](nonadditive/admissible/proof-sources.sha256) · [Compiled submission](nonadditive/admissible/proof-library.sha256)

The standalone comparator is pinned to commit `1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6` for Lean 4.30. Its upstream lockfile pins lean4export and Lean4Checker. Set `COMPARATOR_DIR` to reuse a matching built checkout. [Pinned Comparator source and documentation](https://github.com/leanprover/comparator/tree/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6)

The [archived manuscript receipt](nonadditive/manuscript/receipts.json) binds the TeX digest at verification time to the eight-target replay. The [formal–informal correspondence](../../PROOF-PATH.md#formal-informal-correspondence) identifies the Lean corollary in manuscript units and the proof differences.

## Deterministic catalogue

From the Lean project directory, build the public package and run the frozen S16 challenge with both kernels.

```sh
lake build +CapacityGap
python3 verification/check.py deterministic-catalogue --compiled --nanoda
python3 verification/check.py deterministic-blocks --compiled --nanoda
```

The first suite compares three frozen statements for the same ordered pair. They bound all independent blocklengths, give the mutual information of the Bell measurement, and bound the capacity, Holevo and minimum-output-entropy gaps. The suite pins the local definitions used by all three statements. Its only mathematical hypotheses on the parameters are primality, the lower bound on $\ln p$, and the stated size cutoff. The second suite compares four intermediate statements covering the bad-form frequency, heterogeneous Weyl moment, averaged row contradiction, and exceptional-output estimate. The vendored model uses HSW regularization. [Frozen end-to-end statement](DeterministicSeparationChallenge.lean) · [End-to-end receipt](nonadditive/deterministic/receipts.json) · [Intermediate receipt](nonadditive/deterministic/blocks-receipts.json)

### Revised catalogue and one-shot code

Run `python3 verification/check.py revised-catalogue --compiled --nanoda` from `lean/` after `lake build +CapacityGap`. Five frozen declarations cover the revised all-blocklength margin and cutoff, the measured Bell rate, the three additivity gaps, the one-use code with its message-by-message Born error bound, and the limit as the even channel size grows. [Operational challenge](RevisedOneShotChallenge.lean) · [Fixed-prime limit](RevisedDecayChallenge.lean) · [Five-target receipt](nonadditive/revised-catalogue/receipts.json)

The historical-margin control submits the proof of the earlier all-blocklength theorem under the revised target name. Comparator must reject the statement mismatch. To reproduce the control, run `python3 verification/check.py deterministic-revised-separation --compiled --nanoda --candidate verification/nonadditive/revised-catalogue/ArchivedMarginControl.lean`. The expected exit status is 1. [Control transcript](nonadditive/revised-catalogue/archived-margin-control.log)

## Independent kernel replay with nanoda

Run `python3 verification/check.py nonadditive-release --compiled --nanoda` after building the public package and the pinned checkers. The release group checks eight frozen targets against one compiled proof library. Individual targets can be selected by name. [Archived Nonadditive receipts](nonadditive/admissible/receipts.json) · [Archived combined transcript](nonadditive/admissible/nonadditive-release.log) · [Reference rejection](nonadditive/admissible/reference-control.log) · [Earlier seven-target receipt](nonadditive/receipts.json)

The `--nanoda` flag enables Comparator's upstream nanoda integration for the selected target. After comparing the frozen statement and checking the axiom dependencies, Comparator sends the solution export to nanoda with the same three permitted axioms. It then replays the solution in Lean's default kernel. The verification command requires exit status zero and both kernel acceptance messages. Each run's `result.json` records nanoda's verdict and the SHA-256 hash of `comparator.log`. [Build and replay commands](../../README.md#comparator-with-nanoda) · [Upstream checking code](https://github.com/leanprover/comparator/blob/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6/Main.lean#L153-L262)

## Independent row queries and (9)

From `lean/`, run the following with the pinned Comparator and nanoda executables installed.

```sh
lake build +CapacityGap
python3 verification/check.py sm-current --compiled --nanoda
python3 verification/check.py sm-bits --compiled --nanoda
python3 verification/check.py sm-bin-width --compiled --nanoda
python3 verification/check.py sm-reported-bits --compiled --nanoda
lake env lean verification/SMRowPath.lean
```

The nine targets in `sm-current` comprise five scalar estimates for the retention, secant and stationary-tilt calculations, the completed-mask test identity, the finite row-query bound in bits, the 1.022/1.696 bounds for (9), and the bit-valued separation theorem. The frozen end-to-end statement specifies the physical channel pair and both independently chosen blocklengths. [Current receipt](nonadditive/sm-current/receipts.json) · [Kernel log](nonadditive/sm-current/comparator.log) · [Proof dependencies](nonadditive/sm-current/proof-path.log)

The `sm-bits` suite checks the bit-valued row inequality, exact and rounded entropy estimates, (9), and both forms of the end-to-end theorem. Its reference includes the entropy deficit of the same fixed channel for every positive tensor power. [Bit-valued challenges and kernel verdicts](nonadditive/sm-bits/receipts.json)

The earlier `sm-rows` suite compares the arbitrary-word inequality, the numerical lower bound and incompatible rates in nats, (9) in bits, and the admissible-form separation. The end-to-end challenge fixes the physical channels before quantifying over the two blocklengths. The proof-dependency check follows the exported declaration's Lean proof bodies through the independent sampling law, strong subadditivity, the physical Fourier ensemble and the numerical contradiction. [Frozen row inequality](SMRowQueryChallenge.lean) · [Frozen separation](SMRowSeparationChallenge.lean) · [Proof-dependency check](SMRowPath.lean) · [Receipt and kernel verdicts](nonadditive/sm-rows/receipts.json)

## Checking an end-to-end theorem

```sh
python3 verification/check.py strict
python3 verification/check.py main
python3 verification/check.py nonadditive-typical --compiled --nanoda
python3 verification/check.py nonadditive-admissible --compiled --nanoda
python3 verification/check.py nonadditive-form-scaling --compiled --nanoda
python3 verification/check.py nonadditive-admissible --compiled --control reference
python3 verification/check.py quantitative
python3 verification/check.py main --candidate /path/to/SubmittedMain.lean
```

The default submission imports the relevant production module. A missing declaration, a changed statement, a forbidden axiom, or a failed kernel replay returns a nonzero exit code. A candidate file may import project modules and must export the comparator target named by the run.

| Check | Target |
| --- | --- |
| `strict` | One finite displacement family and one positive margin apply to every positive tensor power and every joint input density. |
| `main` | One pair of finite Kraus channels witnesses both strict inequalities of Theorem 1, in bits. |
| `nonadditive` | The two Kraus samplers, joint dimensions with flags, Bell benchmark and a common margin at independent blocklengths along square chart sizes. |
| `nonadditive-measured` | The classical Shannon information of a specified Bell encoding and a single measurement on the actual finite pair. The exact measured rate strictly exceeds the sum of the two separately regularized capacities. |
| `nonadditive-scaling` | Two-sided linear scaling of the capacity, Holevo and minimum-output-entropy gaps in both register sizes, including equality of the latter two gaps, along square chart sizes. |
| `nonadditive-typical` | The probability lower bound at every sufficiently large even size. For each successful drawn form, the challenge fixes the Weyl representation and both samplers, states the conditional entropy shortfall for every entangled block input, and bounds the independent and regularized rates. |
| `nonadditive-admissible` | At every sufficiently large even size, the challenge counts all draws meeting the four admissibility conditions and requires one common positive rate margin for every such form. Both separate coding blocklengths may be chosen after fixing the pair. |
| `nonadditive-form-scaling` | For every sufficiently large even size, at the stated probability, the same form-dependent physical pair gives two-sided bounds for all three gaps in terms of both register sizes. |
| `nonadditive-release` | The six Nonadditive statements and the original `strict` and `main` statements in a single export and kernel replay. |
| `quantitative` | For the explicit prime and every even dimension parameter above the supplement's threshold, there exists a pair with the prescribed input dimensions and both numerical gap bounds. This target covers the finite existential consequence of the construction. |
| `budget`, `coefficient`, `prime` | Incompatibility of the two information bounds, a lower bound on the displayed coefficient in bits, and primality of the stated integer. |
| `moments` | Two-copy identity, tensor regrouping, and a density matrix’s moment on an arbitrary finite set of blocks bounded by a single operator norm to the number of blocks. |
| `enumerators`, `random` | Hamming weight estimate from two information sets, isotropic closed-word estimate, random alternating-form character cancellation and weighted array count. |
| `channels`, `readout` | Expected log-support deficit, Weyl displacement of Bell labels, existence and explicit output of a flagged Kraus channel, and a Holevo bound assuming an explicit diagonal output law. |
| `spectral`, `mask-entropy` | Average normalized trace for explicit twisted regular shifts, equality of the doubled and regular operator norms under the Weyl relations, and an arbitrary-block von Neumann entropy bound given the spectral and mask-action hypotheses. |
| `list` | Mean squared additive-character coefficient of a uniformly chosen list of fixed cardinality. |
| `tilting` | Finite change of measure and the mask entropy deficit under an explicit radial moment inequality. |
| `uniform` | At dimension parameter `m = 2k²`, the exceptional fraction is at most `(m+1)/p^m`. The same good set works for every blocklength, real weight in [0, 1], and joint density matrix under the stated Weyl relations. |
| `selection` | Selection of one finite witnessing pair under the premise excluding every approximating sequence with growing chart sizes and freely varying separate blocklengths. |
| `operational`, `capacity` | Finite-block criteria, tensor superadditivity, blocking homogeneity, and equivalence of the two existence claims under blocking, and the finite gap conditional on two uniform single-channel bounds and the joint Holevo bound. |

To replay the complete set of component goals against a freshly built package, run the suites in sequence:

```sh
(
  set -e
  lake build
  for suite in prime budget coefficient operational enumerators moments channels tilting capacity random readout spectral mask-entropy selection list uniform shift-packing twirl-entropy strict-masks list-recovery strict-effects contact-increment physical-chart recovery-information
  do
    python3 verification/check.py "$suite" --compiled
  done
)
```

The statements live in the `*Challenge.lean` files. Each challenge declares its own expected theorem, using `sorry` for its proof. The solution must independently supply a proof without that axiom. `frozen.sha256` records the statements. The main, quantitative, prime, budget and coefficient targets were recorded before their respective submissions. Several additional checks were written alongside or after their corresponding component proofs. The quantum statements use the imported model of finite Kraus channels, the base-two Holevo quantity and its supremum over positive tensor powers. HSW supplies the interpretation of the regularized expression as operational capacity outside this Lean development.

For statements with nested algebra instances and dependent register types, Lean can elaborate the same notation differently across imports. The Nonadditive targets use the existing reference-type adapter. The verifier copies the frozen statement under a fresh name and fixes both the challenge and solution to that elaborated type. The solution applies the production theorem. Using the reference's placeholder proof instead introduces `sorryAx`, which Comparator rejects. A saved negative control exercises this path. [Control transcript](nonadditive/admissible/reference-control.log) · [Adapter implementation](check.py)

For the original `strict` and `main` targets, Comparator compares the production theorem directly to the unchanged frozen statement. The public capacity theorem now selects its witnesses from the Nonadditive dilation construction. [Shortfall signature](../CapacityGap/ShortfallClaim.lean) · [Capacity proof](../CapacityGap/CapacitySeparation.lean)

## Trusted inputs and sandbox

The verifier checks the Git revisions of the prepared mathlib packages and the hashes of all 40 vendored model source files before staging model oleans. The Lean toolchain, installed tools, local dependency builds and caches, and the verifier files themselves are trusted inputs. Build the vendored model in a clean workspace from the pinned sources to remove dependence on an existing local model cache. The default proof-source mode compiles every reachable project proof module in the isolated build. For locally produced model caches, `COMPARATOR_MODEL_CACHE` can point at a different prepared checkout when every model source hash agrees.

The local macOS runs use the included `sandbox-exec` adapter, which permits reads and restricts writes to the current run’s `.lake` directory and `/dev/null`. They use Lean's default kernel. On Linux use the upstream landrun and systemd isolation when checking adversarial submissions. From the Lean project directory with `landrun` on `PATH`, invoke the Linux entry point:

```sh
verification/check-linux.sh main --candidate /path/to/SubmittedMain.lean
```

The Linux entry point requires a non-root user, checks the sandbox permits a write inside its test directory and rejects a write outside it, and passes the upstream `RestrictAddressFamilies=~AF_UNIX` property to a transient user systemd service. The pinned upstream Ubuntu CI checks out Landrun and builds it with `go build -o landrun cmd/landrun/main.go`. On a Linux host this can be done in a separate tools directory. The repository snapshots here were checked on macOS. [Upstream Ubuntu workflow](https://github.com/leanprover/comparator/blob/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6/.github/workflows/lean_action_ci.yml)

The negative controls substitute the statement `True`, retain the correct statement with a `sorry` proof, or try to discharge a polymorphic review target using the reference proof itself. A control run succeeds only when upstream Comparator fails for the expected reason. [Upstream trust assumptions](https://github.com/leanprover/comparator/blob/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6/README.md)
