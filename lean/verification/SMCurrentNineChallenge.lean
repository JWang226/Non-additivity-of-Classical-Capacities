import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.LiminfLimsup

open Filter
open scoped Topology
namespace Nonadditivity.SMRows

theorem equationNine_current (information : ℕ → ℝ)
    (upper : ∀ a > Real.logb 2 2.03, ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i) :
    limsup information atTop < 1.022 ∧ 1.696 < liminf information atTop := by
  sorry

end Nonadditivity.SMRows
