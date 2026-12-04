import CapacityGap.OneShotError
import CapacityGap.OneShotWideParameters

/-! The maximal-error guarantee tends to zero along the deterministic
catalogue as the channel size grows at fixed prime. -/

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Filter Topology

/-- The size parameter is the number of channel-coordinate pairs. This is
the explicit error estimate of the one-shot corollary evaluated at width
`2 * H`. -/
theorem catalogue_one_shot_error_tendsto (p : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) :
    let g := 1 / (2 * (p : ℝ))
    let W := QIT.log2 ((p : ℝ) / Nat.sqrt p)
    Tendsto (fun H : ℕ => Real.exp (-((2*H : ℕ) : ℝ)*g^2/(8*W^2)) +
      (2 : ℝ)^(-((2*H : ℕ) : ℝ)*g/4)) atTop (𝓝 0) := by
  intro g W
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hg : 0 < g := by dsimp [g]; positivity
  have hW : 0 < W :=
    (OneShotParameters.wide_parameters (Classical.choice (QualitativeParameters.wide_bounds p big)) big).1
  obtain ⟨c, hc, bound⟩ := OneShot.error_exponential hg hW
  have damped : Tendsto (fun m : ℕ => Real.exp (-(c*(m:ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_natCast_atTop_atTop)
  have majorant : Tendsto (fun m : ℕ => 2 * Real.exp (-(m:ℝ)*c)) atTop (𝓝 0) := by
    simpa [mul_comm c, neg_mul] using damped.const_mul 2
  have limit := squeeze_zero (fun m : ℕ => by positivity :
      ∀ m : ℕ, 0 ≤ Real.exp (-(m:ℝ)*g^2/(8*W^2)) + (2:ℝ)^(-(m:ℝ)*g/4)) bound majorant
  exact limit.comp (tendsto_atTop_mono (fun H : ℕ => by change H ≤ 2*H; omega) tendsto_id)

end Nonadditivity.DeterministicCatalogue
