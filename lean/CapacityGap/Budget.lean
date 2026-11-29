import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace Nonadditivity

theorem informationBudgetContradiction :
    ∀ x : ℝ, x ≤ (71 : ℝ) / 100 →
      (1224 : ℝ) / 1000 - (52 : ℝ) / 100 * ((15 : ℝ) / 2000) * ((694 : ℝ) / 1000)
        - (1 : ℝ) / 100000 - (4875 : ℝ) / 100 * ((51 : ℝ) / 100) *
            ((22 : ℝ) / 10 * ((15 : ℝ) / 2000) + (116 : ℝ) / 1000000) ≤ x → False := by
  intro x hu hl
  linarith

set_option exponentiation.threshold 6000 in
theorem exampleGapCoefficient :
    let p : ℕ := 1209 * 2 ^ 2886 + 1
    (211 : ℝ) / 10 ^ 477 <
      1 / (2 * (10 : ℝ) ^ 32 * (Nat.sqrt p : ℝ) * (Real.log p) ^ 2 * Real.log 2) := by
  let p : ℕ := 1209 * 2 ^ 2886 + 1
  change (211 : ℝ) / 10 ^ 477 <
    1 / (2 * 10 ^ 32 * (Nat.sqrt p : ℝ) * (Real.log p) ^ 2 * Real.log 2)
  have hp : 1 < p := by decide +kernel
  have hs : Nat.sqrt p < 84625 * 10 ^ 431 := Nat.sqrt_lt'.2 (by decide +kernel)
  have hs' : (Nat.sqrt p : ℝ) ≤ 84625 * 10 ^ 431 := by exact_mod_cast hs.le
  have hspos : 0 < Nat.sqrt p := Nat.sqrt_pos.2 (by omega)
  have upper : p ≤ 2 ^ 2897 := by decide +kernel
  have upper' : (p : ℝ) ≤ (2 : ℝ) ^ 2897 := by exact_mod_cast upper
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hlogpos := Real.log_pos hp'
  have hlog : Real.log p ≤ 2009 := by
    calc
      Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ 2897) :=
        Real.log_le_log (lt_trans zero_lt_one hp') upper'
      _ = (2897 : ℝ) * Real.log 2 := by simp only [Real.log_pow, Nat.cast_ofNat]
      _ ≤ 2009 := by linarith only [Real.log_two_lt_d9]
  have hlog2 : Real.log 2 ≤ (6932 : ℝ) / 10000 := by linarith [Real.log_two_lt_d9]
  have hsq : (Real.log p) ^ 2 ≤ (2009 : ℝ) ^ 2 := by gcongr
  have hd : 0 < 2 * (10 : ℝ) ^ 32 * (Nat.sqrt p : ℝ) * (Real.log p) ^ 2 * Real.log 2 :=
    by positivity
  apply (lt_div_iff₀ hd).2
  calc
    _ ≤ (211 : ℝ) / 10 ^ 477 *
        (2 * 10 ^ 32 * (84625 * 10 ^ 431) * 2009 ^ 2 * (6932 / 10000)) := by gcongr
    _ < 1 := by norm_num

end Nonadditivity
