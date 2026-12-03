import CapacityGap.DeterministicCatalogueSeparation

/-! Supplemental Theorem S16 in the public channel model. The matrix list is indexed
solely by the prime and the requested even dimension. The rate indices in the
vendored model count the additional uses after the first. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

theorem explicit_all_blocklengths (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : thresholdSize p ≤ 2*H) :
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
      m/(4*(p : ℝ)^128) ≤ bell) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m/(4*(p : ℝ)^128) ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi := by
  intro q two xs P Q m bell
  have rates := explicit_capacity_gap big size two q
  change P.regularizedHolevo + Q.regularizedHolevo + m/(4*(p:ℝ)^128) ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi at rates
  refine ⟨ordered_dimensions p H two q.l _ _, ?_, rates⟩
  intro r s
  exact (add_le_add_left (add_le_add (P.normalizedPowerHolevo_le_regularized r)
    (Q.normalizedPowerHolevo_le_regularized s)) _).trans rates.1

end Nonadditivity.DeterministicCatalogue
