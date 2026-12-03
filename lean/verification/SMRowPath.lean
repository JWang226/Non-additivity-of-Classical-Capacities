import CapacityGap.SMSeparationBits
import Lean.Util.FoldConsts

/-! Check which proof the end-to-end declaration actually uses. Comparator
checks the mathematical statement and its axioms; two proofs of that
statement could use different recovery arguments. -/

open Lean Elab Command

private def projectName (n : Name) : Bool :=
  (`Nonadditivity).isPrefixOf n || n.toString.startsWith "_private.CapacityGap." ||
    (`QIT).isPrefixOf n || n.toString.startsWith "_private.QIT."

/-- Follow the bodies of imported declarations, including private proof auxiliaries. -/
private def proofDependencies (env : Environment) (root : Name) : NameSet := Id.run do
  let mut found : NameSet := {}
  let mut pending := #[root]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if found.contains n then continue
    found := found.insert n
    if let some v := (env.find? n).bind (·.value? (allowOpaque := true)) then
      for next in v.getUsedConstants do
        if projectName next && !found.contains next then pending := pending.push next
  return found

run_cmd do
  let root := ``Nonadditivity.smRowAdmissibleSeparation_bits
  let closure := proofDependencies (← getEnv) root
  let required := [
    ``Nonadditivity.NonadditiveList.mean_answer_entropy,
    ``Nonadditivity.SMUniformRows.independent_rows_difference,
    ``Nonadditivity.SMUniformRows.freshRow_transcripts,
    ``Nonadditivity.SMUniformRows.transcript_entropy_lower,
    ``Nonadditivity.SMUniformRows.transcript_conditional_le,
    ``QIT.State.conditionalEntropy_concave,
    ``QIT.State.condMutualInfoABGivenC_nonneg,
    ``Nonadditivity.SMUniformRows.transcript_information,
    ``Nonadditivity.SMUniformRows.tested_fiber,
    ``Nonadditivity.SMUniformRows.uniform_support_information,
    ``Nonadditivity.SMRows.prefix_mixture,
    ``Nonadditivity.Dilation.FormRates.toBits,
    ``Nonadditivity.SMRows.word_information_sharp,
    ``Nonadditivity.SMRows.block_information,
    ``Nonadditivity.SMPhysicalRows.fourier_record,
    ``Nonadditivity.SMPhysicalRows.physical_jensen,
    ``Nonadditivity.SMPhysicalRows.near_records,
    ``Nonadditivity.SMPhysicalRows.record_lower_cofinal,
    ``Nonadditivity.SMRows.numericalLowerBound,
    ``Nonadditivity.SMRows.numericalLowerBound_bits,
    ``Nonadditivity.SMRows.equationNine_current,
    ``Nonadditivity.SMRows.bitConstants,
    ``Nonadditivity.SMPhysicalRows.near_information_bits,
    ``Nonadditivity.SMPhysicalRows.no_near_sequence,
    ``Nonadditivity.SMRowShortfall.uniform_frames]
  for n in required do
    unless closure.contains n do throwError "Missing proof dependency {n}"
    logInfo m!"Reached {n}"
  for n in [`Nonadditivity.TreeRecovery.ensemble_information,
            `Nonadditivity.GlobalRecovery.joint_word,
            `Nonadditivity.MemoryBudget.impossible,
            `Nonadditivity.NonadditiveFrameShortfall.uniform,
            `Nonadditivity.nonadditiveAdmissibleDilationSeparation] do
    if closure.contains n then throwError "Unexpected recovery proof dependency {n}"
  logInfo m!"Checked the proof dependencies of {root}"
