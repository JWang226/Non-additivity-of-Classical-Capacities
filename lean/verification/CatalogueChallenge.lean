import CapacityGap.CatalogueSharpParameters
import CapacityGap.DeterministicCatalogueChannels
import CapacityGap.QualitativeWideParameters
import CapacityGap.CatalogueCharacteristic

/-! Rates and dimensions of the fixed scheduled channel pair at the two manuscript cutoffs. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

theorem catalogue_all_blocklengths (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.wide_bounds p big)
    let two : (2 : ZMod p) ≠ 0 := odd_characteristic big
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let bell := m * (q.l * QIT.log2 ((p : ℝ)/Nat.sqrt p))
    ((Fintype.card P.Input = p^H ∧ Fintype.card Q.Input = p^H) ∧
     Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
     Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H)) ∧
    (∀ r s : ℕ, normalizedPowerHolevo P.channel r + normalizedPowerHolevo Q.channel s +
      m*sharpShortfall p/2 ≤ bell) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m*sharpShortfall p/2 ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi := by
  sorry

theorem catalogue_letter (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : (period p ((p^2+1)/2))^2 ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.wide_bounds p big)
    let two : (2 : ZMod p) ≠ 0 := odd_characteristic big
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let bell := m * (q.l * QIT.log2 ((p : ℝ)/Nat.sqrt p))
    ((Fintype.card P.Input = p^H ∧ Fintype.card Q.Input = p^H) ∧
     Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
     Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H)) ∧
    (∀ r s : ℕ, normalizedPowerHolevo P.channel r + normalizedPowerHolevo Q.channel s +
      m/(2*(p : ℝ)) ≤ bell) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p : ℝ)) ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi := by
  sorry

end Nonadditivity.DeterministicCatalogue
