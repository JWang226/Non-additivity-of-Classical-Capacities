import CapacityGap.SMBitEstimates
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter
open scoped Topology

namespace Nonadditivity.SMRows

/-- Passing from the model's eventual rate bounds in nats to the two limits
in bits per coordinate displayed in (9) of the Letter. -/
theorem equationNine_bits (information : ℕ → ℝ)
    (upper : ∀ a > (1:ℝ), ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < (1.175838:ℝ), ∀ᶠ i in atTop, a ≤ information i) :
    limsup (fun i => information i / Real.log 2) atTop ≤ 1 / Real.log 2 ∧
      1.17 / Real.log 2 ≤ liminf (fun i => information i / Real.log 2) atTop := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let bits (i : ℕ) := information i / Real.log 2
  have upperBits (b : ℝ) (h : 1/Real.log 2 < b) : ∀ᶠ i in atTop, bits i ≤ b :=
    (upper _ ((div_lt_iff₀ pos).mp h)).mono fun i hi => (div_le_iff₀ pos).mpr hi
  have lowerBits (b : ℝ) (h : b < 1.175838 / Real.log 2) : ∀ᶠ i in atTop, b ≤ bits i :=
    (lower _ ((lt_div_iff₀ pos).mp h)).mono fun i hi => (le_div_iff₀ pos).mpr hi
  obtain ⟨hi, lo⟩ := bitRateLimits bits upperBits lowerBits
  exact ⟨hi, (div_le_div_of_nonneg_right (by norm_num) pos.le).trans lo⟩

/-- The incompatibility in (9) uses the liminf and limsup of the same
bits-per-coordinate sequence. -/
theorem contradiction_of_equationNine (information : ℕ → ℝ)
    (upper : ∀ a > (1:ℝ), ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < (1.175838:ℝ), ∀ᶠ i in atTop, a ≤ information i) : False := by
  obtain ⟨sup, inf⟩ := equationNine_bits information upper lower
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let bits (i : ℕ) := information i / Real.log 2
  have above : atTop.IsBoundedUnder (· ≤ ·) bits :=
    ⟨2 / Real.log 2,(upper 2 (by norm_num)).mono fun _ h => div_le_div_of_nonneg_right h pos.le⟩
  have below : atTop.IsBoundedUnder (· ≥ ·) bits :=
    ⟨0,(lower 0 (by norm_num)).mono fun _ h => div_nonneg h pos.le⟩
  have impossible := inf.trans ((liminf_le_limsup above below).trans sup)
  have := (div_le_div_iff_of_pos_right pos).mp impossible
  norm_num at this

end Nonadditivity.SMRows
