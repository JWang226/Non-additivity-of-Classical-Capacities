import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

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
  have pos : 0 < L := by linarith only [hL]
  have coeff : 8 * (15 / L) * L = 120 := by field_simp; norm_num
  have base : (3.675 : ℝ) ≤ (15 / L) * (1 - density) * θ := by
    calc
      (3.675 : ℝ) = (15 / L) * 0.49 * (L / 2) := by field_simp; ring
      _ ≤ (15 / L) * (1 - density) * θ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hdensity]) (by positivity))
          hθ (by positivity) (mul_nonneg (by positivity) (by linarith only [hdensity]))
  have expBound : 1 - Real.exp (-(9 * (15 / L))) ≤ 9 * (15 / L) := by
    linarith only [Real.add_one_le_exp (-(9 * (15 / L)))]
  have penalty : 120 * (9 * (15 / L)) ≤ (0.000162 : ℝ) := by
    rw [show 120 * (9 * (15 / L)) = 16200 / L by ring, div_le_iff₀ pos]
    linarith only [hL]
  intro a ha
  let δ := (1.175838 - a) / 122
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hw := word_lower (3.675 - δ) (by linarith only [base, hδ])
  have ht := test_upper (9 * (15 / L) + δ) (by linarith only [expBound, hδ])
  have ho := vanishes.eventually (eventually_lt_nhds hδ)
  filter_upwards [hw, ht, ho, rows] with i hi he hsmall hr
  rw [coeff] at hr
  dsimp [δ] at hi he hsmall
  linarith only [ha, hi, he, hsmall, hr, penalty]

/-- A single sequence cannot attain both displayed bounds in (9). -/
theorem Nonadditivity.SMRows.incompatibleRates (information : ℕ → ℝ)
    (upper : ∀ a > (1 : ℝ), ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < (1.17 : ℝ), ∀ᶠ i in atTop, a ≤ information i) : False := by
  obtain ⟨i, hu, hl⟩ := ((upper 1.05 (by norm_num)).and (lower 1.10 (by norm_num))).exists
  linarith only [hu, hl]
