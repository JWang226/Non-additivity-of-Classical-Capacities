import Mathlib.Analysis.SpecialFunctions.Log.Basic

theorem Nonadditivity.Verification.changeOfMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ ν F : ι → ℝ) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hF : ∀ i, 0 < F i) (h1 : ∑ i, μ i = 1) :
    ∑ i, μ i * Real.log (F i) ≤
      (∑ i, μ i * Real.log (μ i / ν i)) + Real.log (∑ i, ν i * F i) := by
  sorry
