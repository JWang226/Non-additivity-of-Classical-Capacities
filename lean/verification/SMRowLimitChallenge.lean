import Mathlib.Analysis.SpecialFunctions.Exp

open Filter
open scoped Topology

/-- The lower estimate in (9), in nats. All three rates are per coordinate.
The word, test and row estimates are the three inputs from the SM. -/
theorem Nonadditivity.SMRows.numericalLowerBound
    (L density θ : ℝ) (hL : 10^8 ≤ L) (hdensity : density ≤ 0.51) (hθ : L / 2 ≤ θ)
    (word rejection information overhead : ℕ → ℝ)
    (word_lower : ∀ a < (15 / L) * (1 - density) * θ, ∀ᶠ i in atTop, a ≤ word i)
    (test_upper : ∀ a > 1 - Real.exp (-(9 * (15 / L))), ∀ᶠ i in atTop, rejection i ≤ a)
    (vanishes : Tendsto overhead atTop (𝓝 0))
    (rows : ∀ᶠ i in atTop,
      0.32 * word i - overhead i - 8 * (15 / L) * L * rejection i ≤ information i) :
    ∀ a < (1.175838 : ℝ), ∀ᶠ i in atTop, a ≤ information i := by
  sorry

/-- A single sequence cannot attain both displayed bounds in (9). -/
theorem Nonadditivity.SMRows.incompatibleRates (information : ℕ → ℝ)
    (upper : ∀ a > (1 : ℝ), ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < (1.17 : ℝ), ∀ᶠ i in atTop, a ≤ information i) : False := by
  sorry
