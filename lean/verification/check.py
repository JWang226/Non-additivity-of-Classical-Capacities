#!/usr/bin/env python3
"""Check one selected target with the pinned upstream Lean Comparator."""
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
    "deterministic-one-shot-decay": ("RevisedDecay", "CapacityGap.OneShotDecay",
        ["Nonadditivity.DeterministicCatalogue.revised_one_shot_error_tendsto"]),
    "deterministic-revised-separation": ("RevisedSeparation", "CapacityGap.DeterministicRevisedSeparation",
        ["Nonadditivity.DeterministicCatalogue.revised_all_blocklengths"]),
    "deterministic-revised-readout": ("RevisedReadout", "CapacityGap.RevisedCatalogueGaps",
        ["Nonadditivity.DeterministicCatalogue.revised_measured_gap"]),
    "deterministic-revised-gaps": ("RevisedGaps", "CapacityGap.RevisedCatalogueGaps",
        ["Nonadditivity.DeterministicCatalogue.revised_three_gaps"]),
    "deterministic-one-shot": ("RevisedOneShot", "CapacityGap.RevisedOneShot",
        ["Nonadditivity.DeterministicCatalogue.revised_one_shot"]),
    "deterministic-gaps": ("DeterministicGaps", "CapacityGap.DeterministicEntropyGap",
                           ["Nonadditivity.DeterministicCatalogue.explicit_three_gaps"]),
    "deterministic-readout": ("DeterministicReadout", "CapacityGap.DeterministicMeasuredSeparation",
                              ["Nonadditivity.DeterministicCatalogue.explicit_measured_gap"]),
    "deterministic-separation": ("DeterministicSeparation", "CapacityGap.DeterministicSeparation",
                                 ["Nonadditivity.DeterministicCatalogue.explicit_all_blocklengths"]),
    "deterministic-capacities": ("DeterministicCapacities", "CapacityGap.DeterministicExceptionalRates",
                             ["Nonadditivity.DeterministicCatalogue.catalogue_capacity_gap_of_good_blocks"]),
    "deterministic-rows": ("DeterministicRows", "CapacityGap.DeterministicEntropy",
                             ["Nonadditivity.DeterministicEntropy.averaged_row_budget_incompatible"]),
    "deterministic-moment": ("DeterministicMoment", "CapacityGap.DeterministicEntropyMoment",
                             ["Nonadditivity.DeterministicEntropy.heterogeneous_good_moment"]),
    "deterministic-frequency": ("DeterministicFrequency", "CapacityGap.DeterministicFrequency",
                             ["Nonadditivity.DeterministicFrequency.bad_fraction"]),
    "sm-current-rates": ("SMContactRates", "CapacityGap.SMContactRates",
                         ["Nonadditivity.SMContactRates." + name for name in
                          ("retention_half", "secant_loss", "enlarged_secant", "stationary_taylor", "collision_loss")]),
    "sm-current-core": ("SMCoreTest", None, ["Nonadditivity.MaskIntersection.completed_mask_test"]),
    "sm-current-row": ("SMCurrentRow", None, ["Nonadditivity.SMRows.word_information_manuscript_bits"]),
    "sm-current-nine": ("SMCurrentNine", "CapacityGap.SMReportedBits", ["Nonadditivity.SMRows.equationNine_current"]),
    "sm-reported-bits": ("SMReportedBits", "CapacityGap.SMReportedBits",
                         ["Nonadditivity.SMRows." + name for name in
                          ("momentCost_bits", "secantCost_bits", "equationNine_displayed")]),
    "sm-bin-width": ("SMBinWidth", "CapacityGap.SMBinWidth",
                     ["Nonadditivity.SMBinWidth." + name for name in
                      ("clipped_sq", "mean_match", "width_vanish", "spectral_mean_match")]),
    "sm-separation-bits": ("SMSeparationBits", None, ["Nonadditivity.smRowAdmissibleSeparation_bits"]),
    "sm-bit-estimates": ("SMBitEstimates", "CapacityGap.SMBitEstimates",
                         ["Nonadditivity.SMRows.bitConstants", "Nonadditivity.SMRows.numericalLowerBound_bits",
                          "Nonadditivity.SMRows.bitRateLimits"]),
    "sm-row-bits": ("SMRowBits", None, ["Nonadditivity.SMRows.word_information_bits"]),
    "sm-equation-nine": ("SMEquationNine", "CapacityGap.SMEquationNine", ["Nonadditivity.SMRows.equationNine_bits"]),
    "sm-row-separation": ("SMRowSeparation", None, ["Nonadditivity.smRowAdmissibleSeparation"]),
    "sm-row-query": ("SMRowQuery", None, ["Nonadditivity.SMRows.word_information"]),
    "sm-row-limit": ("SMRowLimit", "CapacityGap.SMRowLimit", ["Nonadditivity.SMRows.numericalLowerBound",
                                                          "Nonadditivity.SMRows.incompatibleRates"]),
    "recovery-information": ("TreeRecovery", None, ["Nonadditivity.Verification.recoveryInformation"]),
    "physical-chart": ("PhysicalChart", None, ["Nonadditivity.Verification.fixedPhysicalRadial"]),
    "contact-increment": ("ContactIncrement", None, ["Nonadditivity.Verification.contactDivergence"]),
    "strict": ("StrictShortfall", "CapacityGap", ["Nonadditivity.fixedMaskEntropyShortfall"]),
    "nonadditive": ("NonadditiveDilation", "CapacityGap.NonadditiveSeparation", ["Nonadditivity.nonadditiveDilationSeparation"]),
    "nonadditive-scaling": ("NonadditiveScaling", "CapacityGap.NonadditiveScaling", ["Nonadditivity.nonadditiveExtensiveGaps"]),
    "nonadditive-typical": ("NonadditiveTypical", "CapacityGap.NonadditiveTypical", ["Nonadditivity.nonadditiveTypicalDilationSeparation"]),
    "nonadditive-admissible": ("NonadditiveAdmissible", "CapacityGap.NonadditiveAdmissible",
                       ["Nonadditivity.nonadditiveAdmissibleDilationSeparation"]),
    "nonadditive-form-scaling": ("NonadditiveFormScaling", "CapacityGap.NonadditiveScalingTypical",
                         ["Nonadditivity.nonadditiveTypicalExtensiveGaps"]),
    "nonadditive-measured": ("NonadditiveMeasured", "CapacityGap.NonadditiveMeasured", ["Nonadditivity.nonadditiveMeasuredSeparation"]),
    "list-recovery": ("ListRecovery", None, ["Nonadditivity.Verification.listRecovery"]),
    "affinity": ("Affinity", None, ["Nonadditivity.Verification.effectAffinity"]),
    "domination": ("Domination", None, ["Nonadditivity.Verification.adjacentDomination"]),
    "mask-convex": ("MaskConvex", None, ["Nonadditivity.Verification.maskConvex"]),
    "twirl-entropy": ("TwirlEntropy", None, ["Nonadditivity.Verification.twirlEntropy"]),
    "shift-packing": ("ShiftPacking", None, ["Nonadditivity.Verification.shiftPacking"]),
    "collision": ("Collision", None, ["Nonadditivity.Verification.commonCollisionLaw"]),
    "mask-entropy": ("MaskEntropy", None, ["Nonadditivity.Verification.allBlockMaskEntropy"]),
    "selection": ("Selection", None, ["Nonadditivity.Verification.finiteWitnessFromNoApproach"]),
    "norm": ("Spectral", None, ["Nonadditivity.Verification.doubledNorm"]),
    "list": ("List", None, ["Nonadditivity.Verification.listFourierCoefficient"]),
    "uniform": ("Uniform", None, ["Nonadditivity.Verification.simultaneousRadialEvent"]),
    "trace": ("Trace", None, ["Nonadditivity.Verification.meanRegularTrace"]),
    "readout": ("Readout", None, ["Nonadditivity.Verification.flaggedReadout"]),
    "deficit": ("Deficit", None, ["Nonadditivity.Verification.maskDeficit"]),
    "array": ("Array", None, ["Nonadditivity.Verification.survivingArrays"]),
    "phase": ("Phase", None, ["Nonadditivity.Verification.averagedPhase"]),
    "displacement": ("Displacement", None, ["Nonadditivity.Verification.bellDisplacement"]),
    "prime": ("Prime", "CapacityGap.Prime", ["Nonadditivity.examplePrime_prime"]),
    "budget": ("Budget", "CapacityGap.Budget", ["Nonadditivity.informationBudgetContradiction"]),
    "coefficient": ("Coefficient", "CapacityGap.Budget", ["Nonadditivity.exampleGapCoefficient"]),
    "enumerator": ("Enumerator", "CapacityGap.Enumerator", ["Nonadditivity.Enumerator.hamming_weight_enumerator"]),
    "bell": ("Bell", "CapacityGap.Bell", ["Nonadditivity.Bell.flaggedRate"]),
    "moment-bound": ("MomentBound", None, ["Nonadditivity.Verification.productMomentBound"]),
    "flagged": ("Flagged", None, ["Nonadditivity.Verification.flaggedChannel"]),
    "isotropic": ("Isotropic", None, ["Nonadditivity.Verification.isotropicWords"]),
    "gap": ("Gap", None, ["Nonadditivity.Verification.uniformBoundsImplyGap"]),
    "tilt": ("Tilt", None, ["Nonadditivity.Verification.changeOfMeasure"]),
    "moment": ("Moment", "CapacityGap.Moment", ["Nonadditivity.Moment.twoCopy_identity"]),
    "quantitative": ("Quantitative", "CapacityGap", ["Nonadditivity.quantitativeCapacitySeparation"]),
    "product-moment": ("ProductMoment", None, ["Nonadditivity.Verification.productMoment"]),
    "blocking": ("Blocking", None, ["Nonadditivity.Verification.blocking", "Nonadditivity.Verification.productLowerBound",
                                   "Nonadditivity.Verification.oneUseIffRegularized"]),
    "operational": ("Operational", None, [
        "Nonadditivity.Verification.oneUseImpliesCapacity",
        "Nonadditivity.Verification.strictThreshold",
        "Nonadditivity.Verification.finiteJointBlock",
    ]),
    "main": ("Main", "CapacityGap", ["Nonadditivity.unassistedClassicalCapacitySeparation"]),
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


def stage_libraries(lib, needs_model):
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
    if needs_model:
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
    pending = [TYPE_ADAPTERS[s][0] if s in TYPE_ADAPTERS else SUITES[s][1] for s in suites]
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
        artifacts = [*library.glob("CapacityGap.olean*"), *(library / "CapacityGap").rglob("*.olean*")]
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


# For polymorphic matrix/code statements, import order can change which
# definitionally equal algebra-instance expressions Lean inserts. Freeze the
# elaborated type once, then require the production theorem at exactly that type.
# The independent Reference body is unreachable from an accepted solution.
TYPE_ADAPTERS = {
    "sm-current-core": ("CapacityGap.SMCoreTest", "Nonadditivity.MaskIntersection.completed_mask_test",
                        "Nonadditivity.Verification.completedMaskTest", "u"),
    "sm-current-row": ("CapacityGap.SMRowQuery", "Nonadditivity.SMRows.word_information_manuscript_bits",
                       "Nonadditivity.Verification.smCurrentRow", "u"),
    "sm-separation-bits": ("CapacityGap.SMSeparationBits", "Nonadditivity.smRowAdmissibleSeparation_bits",
                           "Nonadditivity.Verification.smRowAdmissibleSeparationBits", ""),
    "sm-row-bits": ("CapacityGap.SMRowQuery", "Nonadditivity.SMRows.word_information_bits",
                    "Nonadditivity.Verification.smRowQueryBits", "u"),
    "sm-row-separation": ("CapacityGap.SMRowSeparation", "Nonadditivity.smRowAdmissibleSeparation",
                          "Nonadditivity.Verification.smRowAdmissibleSeparation", ""),
    "sm-row-query": ("CapacityGap.SMRowQuery", "Nonadditivity.SMRows.word_information",
                     "Nonadditivity.Verification.smRowQuery", "u"),
    "nonadditive-measured": ("CapacityGap.NonadditiveMeasured", "Nonadditivity.nonadditiveMeasuredSeparation",
                     "Nonadditivity.Verification.nonadditiveMeasuredSeparation", ""),
    "nonadditive-form-scaling": ("CapacityGap.NonadditiveScalingTypical", "Nonadditivity.nonadditiveTypicalExtensiveGaps",
                         "Nonadditivity.Verification.nonadditiveTypicalExtensiveGaps", ""),
    "nonadditive": ("CapacityGap.NonadditiveSeparation", "Nonadditivity.nonadditiveDilationSeparation",
            "Nonadditivity.Verification.nonadditiveDilationSeparation", ""),
    "nonadditive-scaling": ("CapacityGap.NonadditiveScaling", "Nonadditivity.nonadditiveExtensiveGaps",
                    "Nonadditivity.Verification.nonadditiveExtensiveGaps", ""),
    "nonadditive-typical": ("CapacityGap.NonadditiveTypical", "Nonadditivity.nonadditiveTypicalDilationSeparation",
                    "Nonadditivity.Verification.nonadditiveTypicalDilationSeparation", ""),
    "nonadditive-admissible": ("CapacityGap.NonadditiveAdmissible", "Nonadditivity.nonadditiveAdmissibleDilationSeparation",
                       "Nonadditivity.Verification.nonadditiveAdmissibleDilationSeparation", ""),
    "recovery-information": ("CapacityGap.TreeRecovery", "Nonadditivity.TreeRecovery.ensemble_information",
                             "Nonadditivity.Verification.recoveryInformation", "u v w"),
    "physical-chart": ("CapacityGap.PhysicalChart", "Nonadditivity.CommonForm.fixed_physical_radial",
                       "Nonadditivity.Verification.fixedPhysicalRadial", ""),
    "contact-increment": ("CapacityGap.ContactIncrement", "Nonadditivity.ContactIncrement.missing_divergence",
                          "Nonadditivity.Verification.contactDivergence", "u"),
    "list-recovery": ("CapacityGap.ListRecovery", "Nonadditivity.ListRecovery.bad_fraction",
                      "Nonadditivity.Verification.listRecovery", "u v"),
    "affinity": ("CapacityGap.Affinity", "Nonadditivity.Affinity.effect_affinity",
                "Nonadditivity.Verification.effectAffinity", "u"),
    "domination": ("CapacityGap.MaskAffinity", "Nonadditivity.MaskAffinity.adjacent_domination",
                "Nonadditivity.Verification.adjacentDomination", "u"),
    "mask-convex": ("CapacityGap.MaskDerivative", "Nonadditivity.MaskDerivative.mean_convex",
                "Nonadditivity.Verification.maskConvex", "u"),
    "twirl-entropy": ("CapacityGap.EntropyTwirl", "Nonadditivity.EntropyTwirl.commutingTwirlEntropy",
                "Nonadditivity.Verification.twirlEntropy", "u v w"),
    "shift-packing": ("CapacityGap.ShiftTests", "Nonadditivity.ShiftTests.shift_test_packing",
                "Nonadditivity.Verification.shiftPacking", "u v"),
    "collision": ("CapacityGap.Collision", "Nonadditivity.Collision.commonCollisionLaw",
                "Nonadditivity.Verification.commonCollisionLaw", "u"),
    "uniform": ("CapacityGap.UniformRadial", "Nonadditivity.UniformRadial.simultaneous_radial_event",
                "Nonadditivity.Verification.simultaneousRadialEvent", ""),
    "list": ("CapacityGap.ListMoment", "Nonadditivity.ListMoment.subset_fourier_attenuation",
             "Nonadditivity.Verification.listFourierCoefficient", ""),
    "norm": ("CapacityGap.RandomMoment", "Nonadditivity.RandomMoment.doubled_norm_eq_regular",
             "Nonadditivity.Verification.doubledNorm", "u"),
    "selection": ("CapacityGap.Selection", "Nonadditivity.Selection.separation_of_noApproach",
                  "Nonadditivity.Verification.finiteWitnessFromNoApproach", "u"),
    "mask-entropy": ("CapacityGap.MaskedPurity", "Nonadditivity.MaskedPurity.entropyAllBlocks",
                     "Nonadditivity.Verification.allBlockMaskEntropy", "u v"),
    "trace": ("CapacityGap.RandomMoment", "Nonadditivity.RandomMoment.mean_regular_trace_bound",
              "Nonadditivity.Verification.meanRegularTrace", ""),
    "readout": ("CapacityGap.BellReadout", "Nonadditivity.BellReadout.holevo_ge_flagged_additive",
                "Nonadditivity.Verification.flaggedReadout", "u v w t"),
    "deficit": ("CapacityGap.Tilt", "Nonadditivity.Tilt.entropyDeficitFromMoment",
                "Nonadditivity.Verification.maskDeficit", "u"),
    "array": ("CapacityGap.RandomForm", "Nonadditivity.RandomForm.surviving_array_weight",
              "Nonadditivity.Verification.survivingArrays", "u"),
    "phase": ("CapacityGap.RandomForm", "Nonadditivity.RandomForm.average_alternating_word_phase",
              "Nonadditivity.Verification.averagedPhase", "u v"),
    "displacement": ("CapacityGap.Flagged", "Nonadditivity.Flagged.weyl_bell_displacement",
                     "Nonadditivity.Verification.bellDisplacement", "u v"),
    "tilt": ("CapacityGap.Tilt", "Nonadditivity.Tilt.changeOfMeasure",
             "Nonadditivity.Verification.changeOfMeasure", "u"),
    "moment": ("CapacityGap.Moment", "Nonadditivity.Moment.twoCopy_identity",
               "Nonadditivity.Verification.twoCopy", "u v"),
    "product-moment": ("CapacityGap.Moment", "Nonadditivity.Moment.product_moment",
                       "Nonadditivity.Verification.productMoment", "u v w"),
    "moment-bound": ("CapacityGap.Moment", "Nonadditivity.Moment.product_moment_le",
                     "Nonadditivity.Verification.productMomentBound", "u v w"),
    "enumerator": ("CapacityGap.Enumerator", "Nonadditivity.Enumerator.hamming_weight_enumerator",
                   "Nonadditivity.Verification.hammingWeight", "u v"),
    "isotropic": ("CapacityGap.Enumerator", "Nonadditivity.Enumerator.isotropic_word_enumerator",
                  "Nonadditivity.Verification.isotropicWords", "u"),
    "flagged": ("CapacityGap.Flagged", "Nonadditivity.Flagged.exists_channel",
                "Nonadditivity.Verification.flaggedChannel", "u v w"),
}


def type_adapter(run, reference_module, source, original_name, adapter):
    module, proof, target, universes = adapter
    declaration = f"theorem {original_name} "
    if source.count(declaration) != 1:
        # A newline ahead of the first binder is also accepted.
        declaration = f"theorem {original_name}\n"
    if source.count(declaration) != 1:
        raise ValueError(f"Expected one independent declaration named {original_name}")
    reference = source.replace(declaration, declaration.replace(original_name, reference_module + ".statement"), 1)
    (run / (reference_module + ".lean")).write_text(reference)
    levels = ",".join(universes.split())
    declaration_levels = f"universe {universes}\n" if levels else ""
    applied_levels = f".{{{levels}}}" if levels else ""
    signature = (declaration_levels + f"theorem {target} : "
                 f"type_of% (@{reference_module}.statement{applied_levels}) := by\n")
    challenge = f"import {reference_module}\n" + signature + "  sorry\n"
    if target == "Nonadditivity.Verification.bellDisplacement":
        proof_body = f"  intro d G _ _ W phase hadd hadj a y z\n  exact {proof} W phase hadd hadj a y z\n"
    elif target == "Nonadditivity.Verification.productMomentBound":
        proof_body = ("  intro V d ι _ _ _ _ _ w W hB ρ hρ htr\n"
                      f"  exact {proof} w W hB ρ hρ htr\n")
    else:
        proof_body = f"  exact @{proof}\n"
    solution = f"import {reference_module}\nimport {module}\n" + signature + proof_body
    return challenge, solution, [target]


GROUPS = {"revised-catalogue": ["deterministic-revised-separation", "deterministic-revised-readout",
                                 "deterministic-revised-gaps", "deterministic-one-shot", "deterministic-one-shot-decay"],
          "deterministic-catalogue": ["deterministic-separation", "deterministic-readout", "deterministic-gaps"],
          "deterministic-blocks": ["deterministic-frequency", "deterministic-moment",
                                   "deterministic-rows", "deterministic-capacities"],
          "sm-current": ["sm-current-rates", "sm-current-core", "sm-current-row", "sm-current-nine", "sm-separation-bits"],
          "sm-bits": ["sm-row-bits", "sm-bit-estimates", "sm-equation-nine", "sm-row-separation", "sm-separation-bits"],
          "sm-rows": ["sm-row-query", "sm-row-limit", "sm-equation-nine", "sm-row-separation"],
          "strict-masks": ["collision", "mask-convex"], "strict-effects": ["domination", "affinity"], "moments": ["moment", "product-moment", "moment-bound"],
          "nonadditive-release": ["main", "strict", "nonadditive", "nonadditive-typical", "nonadditive-admissible", "nonadditive-scaling",
                          "nonadditive-form-scaling", "nonadditive-measured"],
          "enumerators": ["enumerator", "isotropic"],
          "spectral": ["norm", "trace"], "capacity": ["blocking", "gap"], "random": ["phase", "array"],
          "channels": ["displacement", "flagged", "bell"], "tilting": ["tilt", "deficit"]}
NEEDS_MODEL = {"deterministic-one-shot-decay", "deterministic-revised-separation", "deterministic-revised-readout",
               "deterministic-revised-gaps", "deterministic-one-shot", "deterministic-frequency", "deterministic-moment", "deterministic-rows", "deterministic-capacities",
               "deterministic-separation", "deterministic-readout", "deterministic-gaps", "sm-current-core", "sm-current-row", "sm-bin-width", "sm-separation-bits", "sm-row-bits", "sm-row-separation", "sm-row-query", "recovery-information", "physical-chart", "contact-increment", "strict", "list-recovery", "affinity", "domination", "collision", "shift-packing", "twirl-entropy", "mask-convex", "uniform", "norm", "trace", "selection", "mask-entropy", "readout", "displacement", "gap", "main", "quantitative", "blocking", "operational", "moment", "moment-bound",
               "product-moment", "flagged", "nonadditive", "nonadditive-scaling", "nonadditive-typical", "nonadditive-admissible",
               "nonadditive-form-scaling", "nonadditive-measured"}


def stage_targets(run, suites):
    generated, names, challenges, solutions = [], [], [], []
    for suite in suites:
        label, module, targets = SUITES[suite]
        challenge = (HERE / f"{label}Challenge.lean").read_text()
        if suite in TYPE_ADAPTERS:
            reference = f"Reference{label}"
            generated.append(reference)
            challenge, solution, targets = type_adapter(run, reference, challenge, targets[0], TYPE_ADAPTERS[suite])
        elif module:
            solution = f"import {module}\n"
        else:
            solution = (HERE / f"{label}Solution.lean").read_text()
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
    if any(suite.startswith("deterministic-") for suite in suites):
        verify_inputs(ROOT, HERE / "deterministic-model.sha256")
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
    stage_libraries(lib, NEEDS_MODEL.intersection(suites) or args.candidate)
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
    elif args.control == "reference":
        if args.suite not in TYPE_ADAPTERS:
            raise ValueError("Use the reference control with a single polymorphic review target, such as tilt.")
        label = SUITES[args.suite][0]
        solution = challenge.replace("  sorry\n", f"  exact @Reference{label}.statement\n")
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
    test.add_argument("--control", choices=["weak", "sorry", "reference"], help="Require Comparator to reject this invalid submission")
    sys.exit(check(parser.parse_args()))
