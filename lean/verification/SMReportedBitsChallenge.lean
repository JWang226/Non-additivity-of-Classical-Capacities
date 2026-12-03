import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup

/-! Bit bounds as displayed in the Letter and Supplemental Material. -/
open Filter
open scoped Topology
namespace Nonadditivity.SMRows

/-- A natural-exponential moment cost of x gives an overhead of at most 2x bits. -/
theorem momentCost_bits {x : ℝ} (hx : 0 ≤ x) :
    Real.logb 2 (Real.exp x) ≤ 2*x := by
  sorry

/-- The bit-valued secant coefficient covers the KL Taylor remainder
and gives the rejection bound used in the row-query estimate. -/
theorem secantCost_bits {t : ℝ} (ht : 0 ≤ t) :
    (25/3:ℝ)/Real.log 2 ≤ 25/2 ∧ Real.exp (-9*t) ≤ (2:ℝ)^(-(25/2:ℝ)*t) := by
  sorry

/-- Equation (9) for the same sequence in bits, with outward rounding. -/
theorem equationNine_displayed (information : ℕ → ℝ)
    (upper : ∀ a > 1 / Real.log 2, ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i) :
    limsup information atTop < 1.443 ∧ 1.696 < liminf information atTop := by
  sorry

end Nonadditivity.SMRows
