import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.LiminfLimsup

open Filter
open scoped Topology

namespace Nonadditivity.SMRows

/-- Outward rounding of the word entropy, rejection penalty, record information
and retained-register bounds, all in bits per coordinate. -/
theorem bitConstants :
    (5.301 : ℝ) < 3.675 / Real.log 2 ∧ 0.000162 / Real.log 2 < 0.000234 ∧
    (1.696 : ℝ) < 1.175838 / Real.log 2 ∧ 1 / Real.log 2 < 1.443 := by
  sorry

/-- The numerical row estimate on bit-valued word, overhead and information
rates. L is ln p, so the test probability still uses t = 15/L. -/
theorem numericalLowerBound_bits
    (L density θ : ℝ) (hL : 10^8 ≤ L) (hdensity : density ≤ 0.51) (hθ : L / 2 ≤ θ)
    (word rejection information overhead : ℕ → ℝ)
    (word_lower : ∀ a < (15/L)*(1-density)*θ / Real.log 2, ∀ᶠ i in atTop, a ≤ word i)
    (test_upper : ∀ a > 1 - Real.exp (-(9*(15/L))), ∀ᶠ i in atTop, rejection i ≤ a)
    (vanishes : Tendsto overhead atTop (𝓝 0))
    (rows : ∀ᶠ i in atTop, 0.32*word i - overhead i -
      8*(15/L)*(L / Real.log 2)*rejection i ≤ information i) :
    ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i := by
  sorry

/-- The two limits on the same bit-valued sequence under saturation. -/
theorem bitRateLimits (information : ℕ → ℝ)
    (upper : ∀ a > 1 / Real.log 2, ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i) :
    limsup information atTop ≤ 1 / Real.log 2 ∧
      1.175838 / Real.log 2 ≤ liminf information atTop := by
  sorry

end Nonadditivity.SMRows
