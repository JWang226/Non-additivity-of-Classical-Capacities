import CapacityGap.QualitativeParameters
import QIT.Information.Entropy.Entropy

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Filter Topology

theorem revised_one_shot_error_tendsto (p : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) :
    let g := 1 / (2 * (p : ℝ)^12)
    let W := QIT.log2 ((p : ℝ) / Nat.sqrt p)
    Tendsto (fun H : ℕ => Real.exp (-((2*H : ℕ) : ℝ)*g^2/(8*W^2)) +
      (2 : ℝ)^(-((2*H : ℕ) : ℝ)*g/4)) atTop (𝓝 0) := by
  sorry

end Nonadditivity.DeterministicCatalogue
