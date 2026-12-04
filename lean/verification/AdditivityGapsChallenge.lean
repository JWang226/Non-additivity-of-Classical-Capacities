import CapacityGap.CatalogueSharpParameters
import CapacityGap.DeterministicCatalogueChannels
import CapacityGap.QualitativeWideParameters
import CapacityGap.CatalogueCharacteristic

import CapacityGap.NonadditiveEntropy

/-! Extensive capacity, Holevo, and minimum-output-entropy gaps on the ordered catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

theorem catalogue_three_gaps (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.wide_bounds p big)
    let two : (2 : ZMod p) ≠ 0 := odd_characteristic big
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let J := tensorChannel P Q
    let loss := NonadditiveEntropy.minimumEntropyBits P.channel +
      NonadditiveEntropy.minimumEntropyBits Q.channel - NonadditiveEntropy.minimumEntropyBits J.channel
    let gap := m*sharpShortfall p/2
    J.chi - P.chi - Q.chi = loss ∧
    gap ≤ J.regularizedHolevo - P.regularizedHolevo - Q.regularizedHolevo ∧
    gap ≤ J.chi - P.chi - Q.chi ∧ gap ≤ loss := by
  sorry

end Nonadditivity.DeterministicCatalogue
