import CapacityGap.SMRowLimit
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
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [lt_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> repeat' constructor
  all_goals linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9]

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
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have wordNat (a : ℝ) (ha : a < (15/L)*(1-density)*θ) :
      ∀ᶠ i in atTop, a ≤ word i * Real.log 2 :=
    (word_lower _ ((div_lt_div_iff_of_pos_right pos).mpr ha)).mono fun _ h => (div_le_iff₀ pos).mp h
  have rowNat := rows.mono fun i h => mul_le_mul_of_nonneg_right h pos.le
  simp only [sub_mul] at rowNat
  have estimates := numericalLowerBound L density θ hL hdensity hθ
    (fun i => word i * Real.log 2) rejection (fun i => information i * Real.log 2)
    (fun i => overhead i * Real.log 2) wordNat test_upper
    (by simpa using vanishes.mul_const (Real.log 2)) (by
      filter_upwards [rowNat] with i hi
      convert hi using 1
      field_simp)
  intro a ha
  exact (estimates _ ((lt_div_iff₀ pos).mp ha)).mono fun _ h => (mul_le_mul_iff_left₀ pos).mp h

/-- The two limits on the same bit-valued sequence under saturation. -/
theorem bitRateLimits (information : ℕ → ℝ)
    (upper : ∀ a > 1 / Real.log 2, ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i) :
    limsup information atTop ≤ 1 / Real.log 2 ∧
      1.175838 / Real.log 2 ≤ liminf information atTop := by
  have above : atTop.IsBoundedUnder (· ≤ ·) information :=
    ⟨_, upper _ (lt_add_one _)⟩
  have below : atTop.IsBoundedUnder (· ≥ ·) information :=
    ⟨_, lower _ (sub_one_lt _)⟩
  exact ⟨(limsup_le_iff' below.isCoboundedUnder_le above).mpr upper,
    (le_liminf_iff' above.isCoboundedUnder_ge below).mpr lower⟩

end Nonadditivity.SMRows
