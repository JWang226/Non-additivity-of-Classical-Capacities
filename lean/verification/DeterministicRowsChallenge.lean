import Mathlib.Analysis.SpecialFunctions.Log.Base
noncomputable section
namespace Nonadditivity.DeterministicEntropy

theorem averaged_row_budget_incompatible {ι : Type*} [Fintype ι]
    {p : ℝ} (big : 10^8 ≤ Real.log p) (mass : ι → ℝ) (nonneg : ∀ j, 0 ≤ mass j)
    (word information irregular count errors : ι → ℝ)
    (rows : ∀ j, 0.32*word j - irregular j - count j -
        8*(15/Real.log p)*Real.logb 2 p*errors j ≤ information j) :
    let avg := fun f : ι → ℝ => ∑ j, mass j*f j
    5.29 ≤ avg word → avg information ≤ Real.logb 2 2.03 + 0.008 →
    avg irregular ≤ 0.001 → avg count ≤ 0.001 → avg errors ≤ 11*(15/Real.log p) → False := by
  sorry

end Nonadditivity.DeterministicEntropy
