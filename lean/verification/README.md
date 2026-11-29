# Verification with Comparator and nanoda

Comparator accepted both frozen end-to-end theorems. The strict entropy target places a single positive margin before all tensor powers and inputs. The main target requires the same two finite channels in the one-use joint lower bound and the strict comparison of regularized capacities. A control submission with the same statement and a `sorry` proof failed the axiom check. The receipts record each run, the compared declarations, the exit status and log digest. Each compiled-submission receipt also identifies the exact staged library by digest. [Original receipts](receipts.json) · [Original transcripts](transcripts.tar.gz) · [End-to-end receipts](strict-receipts.json) · [End-to-end transcripts](strict-transcripts.tar.gz)

For the current sources, Comparator accepted the strict entropy theorem in `strict-5ibwqof4` and the capacity theorem in `main-d4qslke5` using the rebuilt library. The build reported zero warnings in `CapacityGap`. The transcript bundle also retains the earlier source builds `strict-9ciccqyn` and `main-y9hplyva` with their release source hashes. [Verification transcripts](strict-transcripts.tar.gz)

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

The standalone comparator is pinned to commit `1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6` for Lean 4.30. Its upstream lockfile pins lean4export and Lean4Checker. Set `COMPARATOR_DIR` to reuse a matching built checkout. [Pinned Comparator source and documentation](https://github.com/leanprover/comparator/tree/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6)

## Independent kernel replay with nanoda

Both `strict` and `main` passed on macOS arm64 with Lean 4.30.0 and nanoda 0.4.32. Their staged proof libraries have the same SHA-256 digest as the accepted warning-cleanup builds. [Receipts](nanoda/receipts.json) · [Strict entropy transcript](nanoda/strict.log) · [Capacity transcript](nanoda/main.log)

The `--nanoda` flag enables Comparator's upstream nanoda integration for the selected target. After comparing the frozen statement and checking the axiom dependencies, Comparator sends the solution export to nanoda with the same three permitted axioms. It then replays the solution in Lean's default kernel. The verification command requires exit status zero and both kernel acceptance messages. Each run's `result.json` records nanoda's verdict and the SHA-256 hash of `comparator.log`. [Build and replay commands](../../README.md#comparator-with-nanoda) · [Upstream checking code](https://github.com/leanprover/comparator/blob/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6/Main.lean#L153-L262)

## Checking an end-to-end theorem

```sh
python3 verification/check.py strict
python3 verification/check.py main
python3 verification/check.py quantitative
python3 verification/check.py main --candidate /path/to/SubmittedMain.lean
```

The default submission imports the project's public `CapacityGap` module. A missing declaration, a changed statement, a forbidden axiom, or a failed kernel replay returns a nonzero exit code. The three end-to-end targets have separate invocations and receipts. A candidate file may import project modules and must export the targeted theorem under its exact name.

| Check | Target |
| --- | --- |
| `strict` | One finite displacement family and one positive margin apply to every positive tensor power and every joint input density. |
| `main` | One pair of finite Kraus channels witnesses both strict inequalities of Theorem 1, in bits. |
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

For certain polymorphic targets, Lean may insert different, definitionally equal algebra instances when elaborating the same notation in different import environments. For these targets the verifier builds a reference module from the frozen challenge with only the theorem name changed. The challenge and the solution each declare the same fresh review theorem at the elaborated reference type, for example `type_of% (@ReferenceTilt.statement.{u})`, with all universe levels explicit. In the solution the proof applies the production theorem. The reference declaration contributes its elaborated **type**. Using its placeholder **proof** would introduce `sorryAx` and fail the axiom check. Each reference, challenge, and solution module is archived in the run directory. The end-to-end challenges use direct theorem-name comparison.

The two public qualitative declarations use the argument type of a signature recorded under the original model imports. This preserves the exact elaborated type, including its implicit instances. The declarations are proved by the uniform chart argument and the physical channel bounds. Comparator compares their exported statements directly to the unchanged frozen challenges. [Shortfall signature](../CapacityGap/ShortfallClaim.lean) · [Capacity signature](../CapacityGap/CapacityClaim.lean)

## Trusted inputs and sandbox

The verifier checks the Git revisions of the prepared mathlib packages and the hashes of all 40 vendored model source files before staging model oleans. The Lean toolchain, installed tools, local dependency builds and caches, and the verifier files themselves are trusted inputs. Build the vendored model in a clean workspace from the pinned sources to remove dependence on an existing local model cache. The default proof-source mode compiles every reachable project proof module in the isolated build. For locally produced model caches, `COMPARATOR_MODEL_CACHE` can point at a different prepared checkout when every model source hash agrees.

The local macOS runs use the included `sandbox-exec` adapter, which permits reads and restricts writes to the current run’s `.lake` directory and `/dev/null`. They use Lean's default kernel. On Linux use the upstream landrun and systemd isolation when checking adversarial submissions. From the Lean project directory with `landrun` on `PATH`, invoke the Linux entry point:

```sh
verification/check-linux.sh main --candidate /path/to/SubmittedMain.lean
```

The Linux entry point requires a non-root user, checks the sandbox permits a write inside its test directory and rejects a write outside it, and passes the upstream `RestrictAddressFamilies=~AF_UNIX` property to a transient user systemd service. The pinned upstream Ubuntu CI checks out Landrun and builds it with `go build -o landrun cmd/landrun/main.go`. On a Linux host this can be done in a separate tools directory. The repository snapshots here were checked on macOS. [Upstream Ubuntu workflow](https://github.com/leanprover/comparator/blob/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6/.github/workflows/lean_action_ci.yml)

The negative controls substitute the statement `True`, retain the correct statement with a `sorry` proof, or try to discharge a polymorphic review target using the reference proof itself. A control run succeeds only when upstream Comparator fails for the expected reason. [Upstream trust assumptions](https://github.com/leanprover/comparator/blob/1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6/README.md)
