import CapacityGap.QueryRejectionBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup

open Filter
open scoped Topology
namespace Nonadditivity.SMRows

/-- The two limits in (9) for one information sequence in bits. The rejection
rate is conditional on a query, whose fraction is at most one half. -/
theorem manuscript_limits (t W : ℝ) (ht : t ≤ 15/336) (hW : 0 ≤ t*W)
    (scale : t*W ≤ 0.501*15/Real.log 2)
    (word rejection information overhead : ℕ → ℝ)
    (word_lower : ∀ a < 5.40, ∀ᶠ i in atTop, a ≤ word i)
    (test_upper : ∀ a > 1-(2:ℝ)^(-6*t), ∀ᶠ i in atTop, rejection i ≤ a)
    (vanishes : Tendsto overhead atTop (𝓝 0))
    (rows : ∀ᶠ i in atTop, 0.424*(word i-overhead i)-1.07*t*W*(rejection i/2) ≤ information i)
    (memory : ∀ a > Real.logb 2 2.03, ∀ᶠ i in atTop, information i ≤ a) :
    limsup information atTop < 1.022 ∧ 1.30 < liminf information atTop := by
  have cap := DeterministicCatalogue.query_rejection_cost ht hW scale (le_refl 0.000028)
  have low : ∀ᶠ i in atTop, 1.303 ≤ information i := by
    filter_upwards [word_lower 5.399 (by norm_num),test_upper (1-(2:ℝ)^(-6*t)+0.000028)
      (by linarith),vanishes.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<0.001)),rows]
      with i hw he hh hi
    have cost := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ)≤2))
      (by nlinarith only [hW] : 0 ≤ 1.07*t*W)
    linarith only [cost.trans cap,hw,hh,hi]
  have above : atTop.IsBoundedUnder (· ≤ ·) information := ⟨_,memory _ (lt_add_one _)⟩
  have below : atTop.IsBoundedUnder (· ≥ ·) information := ⟨_,low⟩
  have hi := (limsup_le_iff' below.isCoboundedUnder_le above).mpr memory
  have lo := le_liminf_of_le above.isCoboundedUnder_ge low
  have round : Real.logb 2 2.03 < 1.022 := by
    rw [Real.logb,div_lt_iff₀ (Real.log_pos one_lt_two),show (2.03:ℝ)=2*1.015 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.015),Real.log_two_gt_d9]
  exact ⟨hi.trans_lt round,lt_of_lt_of_le (by norm_num) lo⟩

end Nonadditivity.SMRows
