import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import CapacityGap.SMBitEstimates

/-! Bit bounds as displayed in the Letter and Supplemental Material. -/
open Filter
open scoped Topology
namespace Nonadditivity.SMRows

/-- A natural-exponential moment cost of x gives an overhead of at most 2x bits. -/
theorem momentCost_bits {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (Real.exp x) ≤ 2*x := by
  rw [Real.logb, Real.log_exp, div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  nlinarith only [mul_nonneg hx (show 0 ≤ 2*Real.log 2-1 by linarith [Real.log_two_gt_d9])]

/-- The bit-valued secant coefficient covers the KL Taylor remainder
and gives the rejection bound used in the row-query estimate. -/
theorem secantCost_bits {t : ℝ} (ht : 0 ≤ t) :
    (25/3:ℝ)/Real.log 2 ≤ 25/2 ∧ Real.exp (-9*t) ≤ (2:ℝ)^(-(25/2:ℝ)*t) := by
  constructor
  · rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith [Real.log_two_gt_d9]
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
    nlinarith only [mul_nonneg ht (show 0 ≤ 9-(25/2:ℝ)*Real.log 2 by linarith [Real.log_two_lt_d9])]

/-- Equation (9) for the same sequence in bits, with outward rounding. -/
theorem equationNine_displayed (information : ℕ → ℝ)
    (upper : ∀ a > 1 / Real.log 2, ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i) :
    limsup information atTop < 1.443 ∧ 1.696 < liminf information atTop := by
  obtain ⟨hi, lo⟩ := bitRateLimits information upper lower
  exact ⟨hi.trans_lt bitConstants.2.2.2, bitConstants.2.2.1.trans_le lo⟩

/-- Equation (9) from the retained-state ceiling and the row-query lower rate,
both in bits per displacement coordinate. -/
theorem equationNine_current (information : ℕ → ℝ)
    (upper : ∀ a > Real.logb 2 2.03, ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i) :
    limsup information atTop < 1.022 ∧ 1.696 < liminf information atTop := by
  have above : atTop.IsBoundedUnder (· ≤ ·) information := ⟨_, upper _ (lt_add_one _)⟩
  have below : atTop.IsBoundedUnder (· ≥ ·) information := ⟨_, lower _ (sub_one_lt _)⟩
  have hi := (limsup_le_iff' below.isCoboundedUnder_le above).mpr upper
  have lo := (le_liminf_iff' above.isCoboundedUnder_ge below).mpr lower
  have rounding : Real.logb 2 2.03 < 1.022 := by
    rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),
      show (2.03:ℝ) = 2 * 1.015 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.015),
      Real.log_two_gt_d9]
  exact ⟨hi.trans_lt rounding, bitConstants.2.2.1.trans_le lo⟩

end Nonadditivity.SMRows
