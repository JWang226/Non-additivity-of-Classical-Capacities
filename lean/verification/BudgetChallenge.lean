import Mathlib.Data.Real.Basic

/-- The numerical upper and lower bounds on information per coordinate are incompatible. -/
theorem Nonadditivity.informationBudgetContradiction :
    ∀ x : ℝ, x ≤ (71 : ℝ) / 100 →
      (1224 : ℝ) / 1000 - (52 : ℝ) / 100 * ((15 : ℝ) / 2000) * ((694 : ℝ) / 1000)
        - (1 : ℝ) / 100000 - (4875 : ℝ) / 100 * ((51 : ℝ) / 100) *
            ((22 : ℝ) / 10 * ((15 : ℝ) / 2000) + (116 : ℝ) / 1000000) ≤ x → False := by
  sorry
