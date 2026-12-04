import CapacityGap.CatalogueCharacteristic
import CapacityGap.CatalogueWideAssembly
import CapacityGap.CatalogueInputDimensions

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

/-- Supplemental Theorem S16 at the sharper sufficient width, for independent blocklengths. -/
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
  intro q two xs P Q m bell
  have rates := wide_capacity_gap big size two q
  change P.regularizedHolevo + Q.regularizedHolevo + m*sharpShortfall p/2 ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi at rates
  refine ⟨⟨ordered_input_dimensions p H two q.l _ _, ordered_dimensions p H two q.l _ _⟩, ?_, rates⟩
  intro r s
  exact (add_le_add_left (add_le_add (P.normalizedPowerHolevo_le_regularized r)
    (Q.normalizedPowerHolevo_le_regularized s)) _).trans rates.1

/-- Each eligible size has the fixed channel pair from the Letter. -/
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
  intro q two xs P Q m bell
  have all := catalogue_all_blocklengths p H big ((wide_threshold_le_letter big).trans size)
  have inv := (wide_width_range big).2
  have margin : m/(2*(p:ℝ)) ≤ m*sharpShortfall p/2 := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    nlinarith only [mul_le_mul_of_nonneg_left inv (Nat.cast_nonneg (2*H) : 0 ≤ m)]
  refine ⟨all.1,fun r s => (add_le_add_right margin _).trans ?_,?_,all.2.2.2⟩
  · exact all.2.1 r s
  · exact (add_le_add_right margin _).trans all.2.2.1

end Nonadditivity.DeterministicCatalogue
