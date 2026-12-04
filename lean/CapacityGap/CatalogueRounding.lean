import CapacityGap.CatalogueWideWidths
import QIT.Information.Entropy.Entropy

namespace Nonadditivity.DeterministicCatalogue

/-- Even at the sharper cutoff, rounding the linear code dimension down costs
at most one quarter of the available per-prime margin. -/
theorem catalogue_rounding {p H : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (size : sharpThresholdSize p ≤ 2*H) : QIT.log2 p ≤ ((2*H:ℕ):ℝ)/(4*(p:ℝ)) := by
  let h := sharpHalfWidth p
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have p3 : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos hp])
  have hc : 0 < count p h := (pow_pos (by decide : 0<2) _).trans_le (count_lower p p3 _)
  have sites : 2*h ≤ period p h := Nat.le_mul_of_pos_right _ hc
  have whole : 2*h ≤ 2*H := sites.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans size)
  have scale := (wide_width_scale (p:=p) big (le_refl (2*h))).1
  have fit : (p:ℝ)*(Real.log p)^18 ≤ ((2*H:ℕ):ℝ) := scale.trans (by exact_mod_cast whole)
  have lp : 1 ≤ Real.log (p:ℝ) := by linarith
  have sq := pow_le_pow_right₀ lp (by decide : 2 ≤ 18)
  have l2 := Real.log_two_gt_d9
  change Real.log (p:ℝ)/Real.log 2 ≤ _
  rw [div_le_div_iff₀ (Real.log_pos one_lt_two) (by positivity)]
  have ample : 4*Real.log p ≤ (Real.log p)^18 * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_right (show 8 ≤ Real.log (p:ℝ) by linarith) (by linarith : 0 ≤ Real.log (p:ℝ))
    nlinarith only [h,sq,mul_nonneg (pow_nonneg (zero_le_one.trans lp) 18)
      (show 0 ≤ Real.log 2-1/2 by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left ample hp.le, mul_le_mul_of_nonneg_right fit (Real.log_pos one_lt_two).le]

end Nonadditivity.DeterministicCatalogue
