import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
  sorry

end Nonadditivity.SMRows
