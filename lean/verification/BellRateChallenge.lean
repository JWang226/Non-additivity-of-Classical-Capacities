import CapacityGap.CatalogueSharpParameters
import CapacityGap.DeterministicReadout
import CapacityGap.QualitativeWideParameters
import CapacityGap.CatalogueCharacteristic

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

/-- The receiver measures the outputs of the explicit pair once. The Born-rule
mutual information of that decoder exceeds both separately regularized rates
by the stated margin, for every eligible dimension. -/
theorem catalogue_measured_gap (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.wide_bounds p big)
    let two : (2 : ZMod p) ≠ 0 := odd_characteristic big
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let readout := orderedReadout two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi]) xs
    let m : ℝ := (2*H : ℕ)
    readout.information = m * (q.l * QIT.log2 ((p : ℝ)/Nat.sqrt p)) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m*sharpShortfall p/2 ≤
      readout.information := by
  sorry

end Nonadditivity.DeterministicCatalogue
