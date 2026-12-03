import CapacityGap.DeterministicSeparation
import CapacityGap.DeterministicReadout

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

/-- The receiver measures the outputs of the explicit pair once. The Born-rule
mutual information of that decoder exceeds both separately regularized rates
by the stated margin, for every eligible dimension. -/
theorem explicit_measured_gap (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : thresholdSize p ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.bounds p big)
    let two : (2 : ZMod p) ≠ 0 := NonadditiveForm.two_ne_zero (by linarith only [big])
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let readout := orderedReadout two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi]) xs
    let m : ℝ := (2*H : ℕ)
    readout.information = m * (q.l * QIT.log2 ((p : ℝ)/Nat.sqrt p)) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m/(4*(p : ℝ)^128) ≤
      readout.information := by
  intro q two xs P Q readout m
  have measured := scheduled_readout_information p H two q.l
    (by linarith only [q.retention_lo]) (by linarith only [q.retention_hi])
  refine ⟨measured, ?_⟩
  exact (explicit_all_blocklengths p H big size).2.2.1.trans measured.ge

end Nonadditivity.DeterministicCatalogue
