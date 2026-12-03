import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter
open scoped Topology

/-- The limits in (9) in bits, using the same information sequence for both
bounds. The input thresholds are in nats per coordinate as in the SM. -/
theorem Nonadditivity.SMRows.equationNine_bits (information : ℕ → ℝ)
    (upper : ∀ a > (1:ℝ), ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < (1.175838:ℝ), ∀ᶠ i in atTop, a ≤ information i) :
    limsup (fun i => information i / Real.log 2) atTop ≤ 1 / Real.log 2 ∧
      1.17 / Real.log 2 ≤ liminf (fun i => information i / Real.log 2) atTop := by
  sorry
