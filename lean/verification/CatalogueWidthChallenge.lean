import CapacityGap.CatalogueSharpParameters

noncomputable section
namespace Nonadditivity.DeterministicCatalogue

theorem wide_width_range {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2*sharpHalfWidth p ≤ p^2+1 ∧ (p:ℝ)⁻¹ ≤ sharpShortfall p := by
  sorry

theorem wide_width_order {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    (2*sharpHalfWidth p:ℕ) ≤ (128^2*(10^6:ℝ)^16+2)*(p:ℝ)*(Real.log p)^18 := by
  sorry

theorem wide_threshold_le_letter {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    sharpThresholdSize p ≤ letterThresholdSize p := by
  sorry

theorem wide_double_shortfall {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2/(p:ℝ) ≤ sharpShortfall p := by
  sorry

end Nonadditivity.DeterministicCatalogue
