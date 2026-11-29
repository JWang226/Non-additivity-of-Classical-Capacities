import CapacityGap.FiniteGap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The dimension threshold suffices to absorb the finite-size error in the
gap. Both estimates are uniform over separate blocklengths. -/
namespace Nonadditivity.FiniteGap
open ActualConsequences RegularizedHolevo Operational

theorem finiteSizeError {p m : ℕ} (hp : 10 ≤ p)
    (hm : Real.exp (512 * (p:ℝ)) ≤ (m:ℝ)) :
    (m:ℝ) ^ (-(1:ℝ)/8) + (p:ℝ)/m ≤
      (1 / ((10:ℝ)^32 * (Nat.sqrt p : ℝ) * (Real.log p)^2)) / 2 := by
  have hten : (10:ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (1:ℝ) < p := by linarith
  have hpos : (0:ℝ) < p := by linarith
  have hm' : (0:ℝ) < m := (Real.exp_pos _).trans_le hm
  have hlog := Real.log_pos hp'
  have hroot : 0 < (Nat.sqrt p : ℝ) := by exact_mod_cast Nat.sqrt_pos.2 (by omega : 0 < p)
  have A := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hm (by norm_num : -(1:ℝ)/8 ≤ 0)
  rw [← Real.exp_mul, show 512 * (p:ℝ) * (-1/8) = -(64*p) by ring] at A
  have hpe : (p:ℝ) ≤ Real.exp p := by linarith only [Real.add_one_le_exp (p:ℝ)]
  have B : (p:ℝ)/m ≤ Real.exp (-(64*p)) := by
    apply (div_le_iff₀ hm').2
    calc
      _ ≤ Real.exp ((- (64*(p:ℝ))) + 512*p) := by
        apply hpe.trans
        apply Real.exp_le_exp.2
        linarith
      _ ≤ Real.exp (-(64*(p:ℝ))) * m := by rw [Real.exp_add]; gcongr
  let E := (10:ℝ)^32 * (Nat.sqrt p : ℝ) * (Real.log p)^2
  have hE : 0 < E := by dsimp [E]; positivity
  have e10 : (10:ℝ) ≤ Real.exp p := hten.trans hpe
  have esq : (Nat.sqrt p : ℝ) ≤ Real.exp p :=
    (show (Nat.sqrt p : ℝ) ≤ p by exact_mod_cast Nat.sqrt_le_self p).trans hpe
  have el : Real.log p ≤ Real.exp p := (by linarith only [Real.log_le_sub_one_of_pos hpos] :
    Real.log p ≤ p).trans hpe
  have e4 : (4:ℝ) ≤ Real.exp p := by linarith
  have hk : 4*E ≤ Real.exp (64*p) := by
    calc
      _ ≤ Real.exp p * ((Real.exp p)^32 * Real.exp p * (Real.exp p)^2) := by
        dsimp [E]
        gcongr
      _ = (Real.exp p)^36 := by ring
      _ = Real.exp ((36:ℕ)*(p:ℝ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by norm_num; linarith)
  have upper : 2*Real.exp (-(64*(p:ℝ))) ≤ (1/E)/2 := by
    rw [Real.exp_neg]
    field_simp [hE.ne', (Real.exp_pos (64*p)).ne']
    linarith only [hk]
  exact (add_le_add A B).trans (by simpa only [two_mul] using upper)

set_option exponentiation.threshold 6000 in
/-- For the supplement's prime and dimension, the stated three physical rate
estimates suffice for the numerical lower bound. -/
theorem exampleLowerFromRates (T S : FiniteQuantumChannel) (m : ℕ) (U V : ℝ) :
    let p : ℕ := 1209 * 2 ^ 2886 + 1
    let δ := 1 / ((10:ℝ)^32 * (Nat.sqrt p : ℝ) * (Real.log p)^2)
    let η := (m:ℝ) ^ (-(1:ℝ)/8) + (p:ℝ)/m
    Real.exp (512*(p:ℝ)) ≤ m →
    (∀ n, normalizedPowerHolevo T.channel n * Real.log 2 ≤ m*(U-δ)) →
    (∀ n, normalizedPowerHolevo S.channel n * Real.log 2 ≤ m*(V+η)) →
    (m:ℝ)*(U+V) ≤ (tensorChannel T S).chi * Real.log 2 →
    (m:ℝ)*211/10^477 < (tensorChannel T S).chi - T.regularizedHolevo - S.regularizedHolevo := by
  dsimp only
  intro hm hT hS hBell
  have h := (fromUniformBounds T S m U V _ _
    (finiteSizeError (by decide +kernel) hm) hT hS hBell).1
  have hcoef := mul_lt_mul_of_pos_left exampleGapCoefficient ((Real.exp_pos _).trans_le hm)
  apply lt_of_lt_of_le _ h
  convert hcoef using 1 <;> ring

end Nonadditivity.FiniteGap
