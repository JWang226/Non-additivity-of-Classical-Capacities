# Verify the manuscript theorems

The `manuscript` suite compares the frozen statements in this directory with the submitted declarations. Its targets include Theorem 1, Corollary 2, the admissible-form theorem, the heterogeneous shortfall, the weighted row-query inequality and the two limits in (9). [Target list](check.py) · [Statement hashes](frozen.sha256) · [Model hashes](manuscript-model.sha256)

Both kernels accepted all 24 declarations on the recorded source snapshot. The receipt includes the manuscript hash, proof manifests, and both negative controls. [Receipt](manuscript/receipts.json) · [Comparator transcript](manuscript/comparator.log) · [Submitted sources](manuscript/proof-sources.sha256)

## Run Comparator and nanoda

From `lean/`, prepare the model and dependency cache as described in the [project README](../../README.md#reproduce-the-checks). Run `./verify.sh` for bare Lean. To compare the frozen statements, install Comparator and run

```sh
verification/setup-tools.sh
./verify.sh --comparator
```

To include independent kernel replay, build nanoda and run

```sh
git clone https://github.com/ammkrn/nanoda_lib.git .lake/verification/tools/nanoda
git -C .lake/verification/tools/nanoda checkout --detach 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
cargo build --release --locked --manifest-path .lake/verification/tools/nanoda/Cargo.toml
./verify.sh --nanoda
```

The run directory printed by the checker contains its configuration, the comparator transcript, the proof-source and compiled-library manifests, and the verdicts. With `--nanoda`, a successful run requires acceptance by both kernels. Comparator permits `propext`, `Classical.choice`, and `Quot.sound`. The `sorry` declarations in the frozen reference files specify the targets. Every submitted proof must pass the axiom check.

To exercise the two rejection paths, run

```sh
python3 verification/check.py limits --compiled --control weak
python3 verification/check.py limits --compiled --control sorry
```

The first control submits a theorem with the wrong type. The second submits the specified theorem with an unfinished proof. The script checks the reason for each rejection. A single positive target can also be selected by name, for example `catalogue`, `code`, or `row-query`. [Checker](check.py)

On macOS the included `macos-landrun` adapter supports replay of the local project. For independent submissions on Linux, the `check-linux.sh` entry point checks the upstream Landrun sandbox and starts Comparator under an unprivileged user service. [Linux entry point](check-linux.sh) · [Pinned packages](package-pins.json) · [Vendored model hashes](model.sha256)
