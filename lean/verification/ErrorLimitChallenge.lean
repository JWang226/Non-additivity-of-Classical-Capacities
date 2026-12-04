import CapacityGap.QualitativeWideParameters
import CapacityGap.CatalogueCharacteristic
import QIT.Information.Entropy.Entropy

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Filter Topology

theorem catalogue_one_shot_error_tendsto (p : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) :
    let g := 1 / (2 * (p : ℝ))
    let W := QIT.log2 ((p : ℝ) / Nat.sqrt p)
    Tendsto (fun H : ℕ => Real.exp (-((2*H : ℕ) : ℝ)*g^2/(8*W^2)) +
      (2 : ℝ)^(-((2*H : ℕ) : ℝ)*g/4)) atTop (𝓝 0) := by
  sorry

end Nonadditivity.DeterministicCatalogue
