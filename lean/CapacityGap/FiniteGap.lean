import CapacityGap.Operational
import CapacityGap.Budget
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Extraction of the quantitative separation from estimates on the actual
channels. The per-block estimates and the one-use encoding are explicit
hypotheses here. The unconditional comparator challenge does not have them. -/
namespace Nonadditivity.FiniteGap

open ActualConsequences RegularizedHolevo Operational

set_option exponentiation.threshold 6000 in
/-- The certified alphabet satisfies the supplement's logarithmic threshold. -/
theorem exampleAlphabet :
    (2000 : ℝ) ≤ Real.log ((1209 * 2 ^ 2886 + 1 : ℕ) : ℝ) ∧
    Real.log ((1209 * 2 ^ 2886 + 1 : ℕ) : ℝ) ≤ 2009 := by
  let p : ℕ := 1209 * 2 ^ 2886 + 1
  change 2000 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 2009
  have hlo : (2 : ℕ) ^ 2886 ≤ p := by decide +kernel
  have hhi : p ≤ (2 : ℕ) ^ 2897 := by decide +kernel
  have hlo' : (2 : ℝ) ^ 2886 ≤ p := by exact_mod_cast hlo
  have hhi' : (p : ℝ) ≤ 2 ^ 2897 := by exact_mod_cast hhi
  constructor
  · calc
      _ ≤ (2886 : ℝ) * Real.log 2 := by linarith only [Real.log_two_gt_d9]
      _ = Real.log ((2 : ℝ)^2886) := by simp only [Real.log_pow, Nat.cast_ofNat]
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hlo'
  · calc
      Real.log (p : ℝ) ≤ Real.log ((2 : ℝ)^2897) :=
        Real.log_le_log (lt_of_lt_of_le (by positivity) hlo') hhi'
      _ = (2897 : ℝ) * Real.log 2 := by simp only [Real.log_pow, Nat.cast_ofNat]
      _ ≤ 2009 := by linarith only [Real.log_two_lt_d9]

/-- A finite-use lower bound and two all-length upper bounds imply the gap,
in bits. Each cap is supplied in nats per scalar coordinate. -/
theorem fromUniformBounds (T S : FiniteQuantumChannel) (m : ℕ) (U V δ η : ℝ)
    (herr : η ≤ δ / 2)
    (hT : ∀ n, normalizedPowerHolevo T.channel n * Real.log 2 ≤ m * (U - δ))
    (hS : ∀ n, normalizedPowerHolevo S.channel n * Real.log 2 ≤ m * (V + η))
    (hBell : (m : ℝ) * (U + V) ≤ (tensorChannel T S).chi * Real.log 2) :
    (m : ℝ) * δ / (2 * Real.log 2) ≤
        (tensorChannel T S).chi - T.regularizedHolevo - S.regularizedHolevo ∧
    (m : ℝ) * δ / (2 * Real.log 2) ≤
        (tensorChannel T S).regularizedHolevo - T.regularizedHolevo - S.regularizedHolevo := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have cap (X : FiniteQuantumChannel) (v : ℝ)
      (hv : ∀ n, normalizedPowerHolevo X.channel n * Real.log 2 ≤ v) :
      X.regularizedHolevo * Real.log 2 ≤ v := by
    apply (le_div_iff₀ hlog).1
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    exact (le_div_iff₀ hlog).2 (hv n)
  have hT' := cap T _ hT
  have hS' := cap S _ hS
  have hpad := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have h : (m : ℝ) * δ / (2 * Real.log 2) ≤
      (tensorChannel T S).chi - T.regularizedHolevo - S.regularizedHolevo := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hT', hS', hpad, hBell]
  exact ⟨h, h.trans (by linarith only [(tensorChannel T S).chi_le_regularizedHolevo])⟩

end Nonadditivity.FiniteGap
