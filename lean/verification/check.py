#!/usr/bin/env python3
"""Compare manuscript statements and replay their Lean proofs with the pinned Comparator."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WORK = ROOT / ".lake" / "verification"
TOOLCHAIN = "leanprover/lean4:v4.30.0"
TOOL_REVISIONS = {
    ".": "1cfc5d8ad183bf65efe7accd0efc175b6b8f25b6",
    ".lake/packages/lean4export": "a3e35a584f59b390667db7269cd37fca8575e4bf",
    ".lake/packages/Lean4Checker": "b7398199245524275543dec6113229c9bb4902e5",
}
SUITES = {
    "catalogue": ("Catalogue", "CapacityGap.CatalogueWideTheorem",
        ["Nonadditivity.DeterministicCatalogue.catalogue_all_blocklengths", "Nonadditivity.DeterministicCatalogue.catalogue_letter"]),
    "bell": ("BellRate", "CapacityGap.CatalogueWideGaps",
        ["Nonadditivity.DeterministicCatalogue.catalogue_measured_gap"]),
    "gaps": ("AdditivityGaps", "CapacityGap.CatalogueWideGaps",
        ["Nonadditivity.DeterministicCatalogue.catalogue_three_gaps"]),
    "code": ("BellCode", "CapacityGap.CatalogueWideOneShot",
        ["Nonadditivity.DeterministicCatalogue.catalogue_one_shot", "Nonadditivity.DeterministicCatalogue.catalogue_letter_one_shot"]),
    "decay": ("ErrorLimit", "CapacityGap.OneShotWideDecay",
        ["Nonadditivity.DeterministicCatalogue.catalogue_one_shot_error_tendsto"]),
    "width": ("CatalogueWidth", "CapacityGap.CatalogueWideWidths",
        ["Nonadditivity.DeterministicCatalogue.wide_width_range", "Nonadditivity.DeterministicCatalogue.wide_width_order", "Nonadditivity.DeterministicCatalogue.wide_threshold_le_letter", "Nonadditivity.DeterministicCatalogue.wide_double_shortfall"]),
    "forms": ("AdmissibleForms", "CapacityGap.WideAdmissibleProbability",
        ["Nonadditivity.NonadditiveAdmissibility.wide_finite_probability", "Nonadditivity.NonadditiveAdmissibility.wide_probability"]),
    "single-form": ("AdmissibleRates", "CapacityGap.WideAdmissibleRates",
        ["Nonadditivity.NonadditiveAdmissibility.wide_form_rates", "Nonadditivity.NonadditiveAdmissibility.wide_admissible_separation_bits"]),
    "row-query": ("WeightedRow", "CapacityGap.CatalogueWideRowQuery",
        ["Nonadditivity.SMRows.wide_word_information_bits"]),
    "weighted-recovery": ("WeightedRecovery", "CapacityGap.CurrentWeightedProbability",
        ["Nonadditivity.NonadditiveList.weighted_exceptional_fraction"]),
    "shortfall": ("MaskShortfall", "CapacityGap.CatalogueWideTrial",
        ["Nonadditivity.DeterministicEntropy.Physical.wide_mask_deficit"]),
    "limits": ("Limits", "CapacityGap.ManuscriptLimits",
        ["Nonadditivity.SMRows.manuscript_limits"]),
    "query-shift": ("SharpQueries", "CapacityGap.CatalogueSharpQueries",
        ["Nonadditivity.DeterministicEntropy.Physical.shift_on_queries"]),
    "exceptional-input": ("SharpInput", "CapacityGap.CatalogueSharpInputPenalty",
        ["Nonadditivity.DeterministicCatalogue.ordered_rate_le_good_input", "Nonadditivity.DeterministicCatalogue.ordered_pair_input_cost"]),
    "singular-states": ("SMFinitePenalty", "CapacityGap.SMFiniteShiftPenalty",
        ["Nonadditivity.SMFiniteShift.tilted_trace", "Nonadditivity.SMFiniteShift.effect_shift_penalty"]),
}


def verify_inputs(directory, manifest):
    for line in manifest.read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        if hashlib.sha256((directory / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Frozen input differs: {directory / name}")


def check_revision(directory, expected):
    actual = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
    if actual != expected:
        raise ValueError(f"Wrong revision in {directory}: {actual} (expected {expected})")


def stage_libraries(lib):
    pins = json.loads((HERE / "package-pins.json").read_text())
    for name, revision in pins.items():
        package = ROOT / ".lake/packages" / name
        check_revision(package, revision)
        directory = package / ".lake/build/lib/lean"
        if directory.is_dir():
            for item in directory.iterdir():
                if not (lib / item.name).exists():
                    (lib / item.name).symlink_to(item.resolve())
    if not (lib / "Mathlib").is_dir():
        raise ValueError("The pinned mathlib olean cache is missing. Run lake exe cache get.")
    model = ROOT / "vendor/holevo"
    verify_inputs(model, HERE / "model.sha256")
    model_cache = Path(os.environ.get("COMPARATOR_MODEL_CACHE", model))
    if model_cache != model:
        verify_inputs(model_cache, HERE / "model.sha256")
    namespace = lib / "Nonadditivity"
    namespace.mkdir()
    for line in (HERE / "model.sha256").read_text().splitlines():
        _, relative = line.split(maxsplit=1)
        source = model_cache / ".lake/build/lib/lean" / relative
        olean = source.with_suffix(".olean")
        if not olean.is_file():
            # This model module may be unnecessary for the selected suite.
            # A reachable missing import will fail during Lean elaboration.
            continue
        for artifact in olean.parent.glob(olean.name + "*"):
            if not artifact.name.endswith(".hash"):
                (namespace / artifact.name).symlink_to(artifact.resolve())


def require_snapshot_modules(cache, suites):
    """Detect a concurrent rebuild that removed a required proof artifact before staging."""
    pending = [SUITES[s][1] for s in suites]
    seen = set()
    while pending:
        module = pending.pop()
        if not module or module in seen:
            continue
        seen.add(module)
        relative = Path(*module.split("."))
        if not (cache / relative.with_suffix(".olean")).is_file():
            raise ValueError(f"Missing compiled module {module} in snapshot. Finish its Lake build before retrying.")
        for line in (ROOT / relative.with_suffix(".lean")).read_text().splitlines():
            match = re.fullmatch(r"(?:public )?import (CapacityGap(?:\.\w+)*)", line.strip())
            if match:
                pending.append(match.group(1))


def write_manifest(path, base, files):
    relative = sorted(item.relative_to(base).as_posix() for item in files)
    lines = [f"{hashlib.sha256((base / name).read_bytes()).hexdigest()}  {name}\n" for name in relative]
    data = "".join(lines).encode()
    path.write_bytes(data)
    return hashlib.sha256(data).hexdigest()


def stage_project_sources(run, generated_modules, compiled):
    sources = sorted((ROOT / "CapacityGap").rglob("*.lean"))
    if (ROOT / "CapacityGap.lean").is_file():
        sources.append(ROOT / "CapacityGap.lean")
    digests = {}
    if compiled:
        digests["workspace_proof_source_sha256"] = write_manifest(run / "proof-sources.sha256", ROOT, sources)
        library = ROOT / ".lake/build/lib/lean"
        if not (library / "CapacityGap").is_dir():
            raise ValueError("Build the submitted project modules before using --compiled.")
        cache = run / ".lake/build/lib/lean"
        # Snapshot the submission, since a concurrent production build can
        # replace an olean. Only candidate modules enter this namespace.
        artifacts = []
        for source in sources:
            olean = library / source.relative_to(ROOT).with_suffix(".olean")
            artifacts.extend(olean.parent.glob(olean.name + "*"))
        staged = []
        for item in artifacts:
            if item.is_file() and not item.name.endswith(".hash"):
                dest = cache / item.relative_to(library)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(item, dest)
                staged.append(dest)
        digests["compiled_proof_library_sha256"] = write_manifest(run / "proof-library.sha256", cache, staged)
        sources = []
    for path in sources:
        relative = path.relative_to(ROOT)
        if (ROOT / "vendor/holevo" / relative).exists():
            raise ValueError(f"Submission would shadow a trusted model module: {relative}")
        target = run / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
    if not compiled:
        digests["submitted_proof_source_sha256"] = write_manifest(
            run / "proof-sources.sha256", run, [run / path.relative_to(ROOT) for path in sources])
    # Each project module has its own root; the remaining imports resolve only
    # through the trusted library caches prepared above.
    lakefile = 'name = "verification"\nversion = "0.1.0"\n'
    modules = ["Challenge", "Solution", *generated_modules]
    if not compiled:
        modules.append("CapacityGap")
    for root in modules:
        lakefile += f'\n[[lean_lib]]\nname = {json.dumps(root)}\n'
    (run / "lakefile.toml").write_text(lakefile)
    return digests


GROUPS = {"manuscript": list(SUITES)}


def stage_targets(run, suites):
    generated, names, challenges, solutions = [], [], [], []
    for suite in suites:
        label, module, targets = SUITES[suite]
        challenge = (HERE / f"{label}Challenge.lean").read_text()
        solution = f"import {module}\n"
        if len(suites) == 1:
            return challenge, solution, targets, generated
        for prefix, source, lines in [("Challenge", challenge, challenges), ("Solution", solution, solutions)]:
            part = prefix + label
            generated.append(part)
            (run / (part + ".lean")).write_text(source)
            lines.append(f"import {part}\n")
        names.extend(targets)
    return "".join(challenges), "".join(solutions), names, generated


def check(args):
    suites = GROUPS.get(args.suite, [args.suite])
    verify_inputs(HERE, HERE / "frozen.sha256")
    verify_inputs(ROOT, HERE / "manuscript-model.sha256")
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError(f"Expected {TOOLCHAIN}")
    tool = args.tools.resolve()
    for path, revision in TOOL_REVISIONS.items():
        check_revision(tool / path, revision)
    comparator = tool / ".lake/build/bin/comparator"
    exporter = tool / ".lake/packages/lean4export/.lake/build/bin/lean4export"
    landrun = os.environ.get("COMPARATOR_LANDRUN") or shutil.which("landrun")
    if not landrun and platform.system() == "Darwin":
        landrun = str(HERE / "macos-landrun")
    if not landrun:
        raise ValueError("Set COMPARATOR_LANDRUN to your landrun executable.")
    for executable in (comparator, exporter, landrun):
        if not os.access(executable, os.X_OK):
            raise ValueError(f"Missing executable: {executable}")
    if args.nanoda:
        nanoda = shutil.which(os.environ.get("COMPARATOR_NANODA", "nanoda_bin"))
        if not nanoda:
            raise ValueError("Install nanoda_bin or set COMPARATOR_NANODA to its executable path.")
    run_root = WORK / "runs"
    run_root.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix=args.suite + "-", dir=run_root))
    (run / "lean-toolchain").write_text(TOOLCHAIN + "\n")
    print(f"Working directory: {run}", flush=True)
    lib = run / ".lake/build/lib/lean"
    lib.mkdir(parents=True)
    stage_libraries(lib)
    challenge, solution, names, generated = stage_targets(run, suites)
    submission_digests = stage_project_sources(run, generated, args.compiled)
    if args.compiled:
        require_snapshot_modules(lib, suites)
    (run / "Challenge.lean").write_text(challenge)
    if args.control == "weak":
        solution = f"theorem {names[0]} : True := True.intro\n"
        expected = f"Challenge and solution theorem statement do not match: '{names[0]}'"
        names = names[:1]
    elif args.control == "sorry":
        solution = challenge
        expected = "Illegal axiom detected: 'sorryAx'"
    elif args.candidate:
        solution = args.candidate.read_text()
    (run / "Solution.lean").write_text(solution)
    config = {"challenge_module": "Challenge", "solution_module": "Solution",
              "theorem_names": names, "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
              "enable_nanoda": args.nanoda}
    (run / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
    env = dict(os.environ, COMPARATOR_LANDRUN=str(landrun), COMPARATOR_LEAN4EXPORT=str(exporter),
               LEAN_ABORT_ON_PANIC="1")
    if args.nanoda:
        env["COMPARATOR_NANODA"] = str(Path(nanoda).resolve())
    for variable in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(variable, None)
    if not shutil.which("lake", path=env["PATH"]):
        env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    print(f"Targets: {', '.join(names)}\nSandbox: {landrun}", flush=True)
    with (run / "comparator.log").open("w") as log:
        process = subprocess.Popen(["lake", "env", comparator, "comparator.json"], cwd=run, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for line in process.stdout:
            log.write(line)
            log.flush()
            print(line, end="", flush=True)
        status = process.wait()
    output = (run / "comparator.log").read_text()
    summary = {"suite": args.suite, "control": args.control, "compiled_submission": args.compiled,
               "comparator_revision": TOOL_REVISIONS["."], "compared_names": names,
               "comparator_exit": status, "log_sha256": hashlib.sha256(output.encode()).hexdigest(),
               "lean_kernel_accepted": "Lean default kernel accepts the solution" in output.splitlines(),
               **submission_digests}
    if args.nanoda:
        summary["nanoda_accepted"] = "Nanoda kernel accepts the solution" in output.splitlines()
    (run / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    if args.control:
        if status and expected in output:
            print(f"Verified negative control {args.control!r} (Comparator exit {status}).")
            return 0
        print(f"Negative control did not produce the expected rejection: {expected}", file=sys.stderr)
        return 1
    verdicts = {"Lean default kernel accepts the solution", "Your solution is okay!"}
    if args.nanoda:
        verdicts.add("Nanoda kernel accepts the solution")
    if status == 0 and verdicts <= set(output.splitlines()):
        return 0
    return status or 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=sorted(set(SUITES) | set(GROUPS)))
    parser.add_argument("--tools", type=Path, default=os.environ.get("COMPARATOR_DIR", WORK / "tools/comparator"),
                        help="Pinned Comparator checkout with built comparator and lean4export binaries")
    parser.add_argument("--compiled", action="store_true", help="Use the previously built local production submission as input to Comparator")
    parser.add_argument("--nanoda", action="store_true", help="Also require kernel replay by nanoda_bin")
    test = parser.add_mutually_exclusive_group()
    test.add_argument("--candidate", type=Path, help="Lean module exporting the named target")
    test.add_argument("--control", choices=["weak", "sorry"], help="Require Comparator to reject this invalid submission")
    sys.exit(check(parser.parse_args()))
