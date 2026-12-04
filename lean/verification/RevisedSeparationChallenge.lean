import CapacityGap.DeterministicCatalogueChannels
import CapacityGap.QualitativeParameters

/-! Frozen statement of Supplemental Theorem S16. The matrix list is indexed
solely by the prime and the requested even dimension. The rate indices in the
vendored model count the additional uses after the first. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

theorem revised_all_blocklengths (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : (period p ((p^128+1)/2))^2 ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.bounds p big)
    let two : (2 : ZMod p) ≠ 0 := NonadditiveForm.two_ne_zero (by linarith only [big])
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let bell := m * (q.l * QIT.log2 ((p : ℝ)/Nat.sqrt p))
    (Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
     Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H)) ∧
    (∀ r s : ℕ, normalizedPowerHolevo P.channel r + normalizedPowerHolevo Q.channel s +
      m/(2*(p : ℝ)^12) ≤ bell) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p : ℝ)^12) ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi := by
  sorry

end Nonadditivity.DeterministicCatalogue
