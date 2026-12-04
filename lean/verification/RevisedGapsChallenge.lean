import CapacityGap.DeterministicCatalogueChannels
import CapacityGap.QualitativeParameters

import CapacityGap.NonadditiveEntropy

/-! Extensive capacity, Holevo, and minimum-output-entropy gaps on the ordered catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

theorem revised_three_gaps (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : (period p ((p^128+1)/2))^2 ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.bounds p big)
    let two : (2 : ZMod p) ≠ 0 := NonadditiveForm.two_ne_zero (by linarith only [big])
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let J := tensorChannel P Q
    let loss := NonadditiveEntropy.minimumEntropyBits P.channel +
      NonadditiveEntropy.minimumEntropyBits Q.channel - NonadditiveEntropy.minimumEntropyBits J.channel
    let gap := m/(2*(p : ℝ)^12)
    J.chi - P.chi - Q.chi = loss ∧
    gap ≤ J.regularizedHolevo - P.regularizedHolevo - Q.regularizedHolevo ∧
    gap ≤ J.chi - P.chi - Q.chi ∧ gap ≤ loss := by
  sorry

end Nonadditivity.DeterministicCatalogue
