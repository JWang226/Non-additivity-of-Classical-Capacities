import CapacityGap.QualitativeParameters

/-! Write the spectral width (p^{-6/5}) as (a^{-24}), where (a^{20}=p).
This parametrization keeps all powers in the finite error estimates integral. -/
noncomputable section
namespace Nonadditivity.DeterministicContact
open QualitativeParameters

def spectralScale (p : ℕ) : ℝ := Real.exp (Real.log (p:ℝ)/20)

theorem scale_pos (p : ℕ) : 0 < spectralScale p := Real.exp_pos _

theorem scale_pow {p : ℕ} (hp : 0 < p) : spectralScale p ^ 20 = (p:ℝ) := by
  unfold spectralScale
  rw [← Real.exp_nat_mul, show ((20:ℕ):ℝ) * (Real.log (p:ℝ)/20) = Real.log (p:ℝ) by push_cast; ring]
  exact Real.exp_log (Nat.cast_pos.mpr hp)

theorem spectral_width_eq {p : ℕ} (hp : 0 < p) :
    (spectralScale p ^ 24)⁻¹ = (p:ℝ) ^ (-(6:ℝ)/5) := by
  rw [spectralScale, ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr hp)]
  congr 1
  push_cast
  ring

theorem scale_large {p : ℕ} (big : 10^8 ≤ Real.log (p:ℝ)) : 1000 ≤ spectralScale p := by
  unfold spectralScale
  linarith only [big, Real.add_one_le_exp (Real.log (p:ℝ)/20)]

theorem scale_log {p : ℕ} : Real.log (p:ℝ) ≤ 20*spectralScale p := by
  unfold spectralScale
  linarith only [Real.add_one_le_exp (Real.log (p:ℝ)/20)]

/-- The cost of translating the local test, including the full (p/k) factor. -/
theorem scale_translation {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 10^8 ≤ Q.L)
    {old : ℝ} (hold : old ≤ 2 * (spectralScale p ^ 24)⁻¹) :
    4*Real.exp Q.theta*Real.sqrt old ≤ 15/Q.L := by
  let a := spectralScale p
  have ap : 0 < a := scale_pos p
  have large : 1000 ≤ a := scale_large (Q.L_eq ▸ big)
  have prime : 0 < p := (Fact.out : p.Prime).pos
  have apow : a^20 = (p:ℝ) := scale_pow prime
  have pos := Q.root_pos
  have lower : (p:ℝ) < (Q.root+1)^2 := by
    rw [Q.root_eq]
    exact_mod_cast Nat.lt_succ_sqrt' p
  have root1 : 1 ≤ Q.root := by rw [Q.root_eq]; exact_mod_cast Nat.sqrt_pos.mpr prime
  have alower : a^10 ≤ 2*Q.root := by
    have sq : (a^10)^2 < (Q.root+1)^2 := by simpa only [← pow_mul, apow] using lower
    have _ := (sq_lt_sq₀ (by positivity : 0 ≤ a^10) (by positivity : 0 ≤ Q.root+1)).mp sq
    linarith
  have rate : Real.exp Q.theta ≤ 2*a^10 := by
    rw [Q.theta_eq, Real.exp_log (div_pos (Nat.cast_pos.mpr prime) pos), div_le_iff₀ pos, ←apow]
    calc
      a^20 = a^10 * a^10 := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left alower (pow_pos ap 10).le]
  have root : Real.sqrt old ≤ 2*(a^12)⁻¹ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,hold.trans ?_⟩
    rw [mul_pow, inv_pow, ←pow_mul]
    change 2*(a^24)⁻¹ ≤ 2^2*(a^24)⁻¹
    gcongr
    norm_num
  have joint := mul_le_mul rate root (Real.sqrt_nonneg _) (by positivity)
  have algebra : 4*(2*a^10*(2*(a^12)⁻¹)) = 16/a^2 := by field_simp; ring
  have lp : 0 < Q.L := by linarith
  have logBound : Q.L ≤ 20*a := Q.L_eq.trans_le scale_log
  have budget : 16/a^2 ≤ 15/Q.L := by
    rw [div_le_div_iff₀ (by positivity) lp]
    nlinarith only [logBound,mul_le_mul_of_nonneg_right large ap.le]
  linarith only [joint, algebra, budget]

end Nonadditivity.DeterministicContact
