import CapacityGap.DeterministicExceptionalRates

/-! Finite-size and exceptional-coordinate losses for the strengthened gap. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- The local size cutoff makes twice the two-bit finite error at most 4/p^16. -/
theorem revised_finite_size_error {p b : ℝ} (hp : 0 < p) (hb : p ^ 128 ≤ b) :
    4 * b ^ (-(1 / 8 : ℝ)) ≤ 4 / p ^ 16 := by
  have hb₀ : 0 < b := (pow_pos hp _).trans_le hb
  have h : p ^ 16 ≤ b ^ (1 / 8 : ℝ) := calc
    _ = (p ^ (128 : ℕ)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast_mul hp.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hb (by norm_num)
  rw [Real.rpow_neg hb₀.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) (by norm_num)

/-- The exceptional systems and the finite-size correction together leave at
least a half of the good-coordinate shortfall on the whole catalogue. -/
theorem revised_catalogue_rate_gap {p m E R L goodError rate : ℝ}
    (hp : 2 ≤ p) (hm : 0 ≤ m) (hE : 0 ≤ E) (hEm : E ≤ m)
    (hcount : E ≤ 9 * m / p ^ 64) (hR : 0 ≤ R) (hL : L ≤ 3 * p)
    (hε : goodError ≤ 4 / p ^ 16)
    (hsep : rate ≤ (m - E) * (R - 1 / p ^ 12 + goodError) + 2 * E * L) :
    rate + m / (2 * p ^ 12) ≤ m * R := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 ≤ p := hp.trans' (by norm_num)
  have hsmall : 4 / p ^ 16 ≤ 1 / (4 * p ^ 12) := by
    have h : (16 : ℝ) ≤ p ^ 4 :=
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
           _ ≤ p ^ 4 := pow_le_pow_left₀ (by norm_num) hp _
    rw [show (16 : ℕ) = 12 + 4 by decide, pow_add]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left h (pow_pos hp₀ 12).le]
  have hcost : 63 * p / p ^ 64 ≤ 1 / (4 * p ^ 12) := by
    have h : (252 : ℝ) ≤ p ^ 51 :=
      calc (252 : ℝ) ≤ 2 ^ 8 := by norm_num
           _ ≤ p ^ 8 := pow_le_pow_left₀ (by norm_num) hp _
           _ ≤ p ^ 51 := pow_le_pow_right₀ hp₁ (by norm_num)
    rw [show (64 : ℕ) = (12 + 1) + 51 by decide, pow_add, pow_succ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_pos (pow_pos hp₀ 12) hp₀).le]
  have hpen : E * (1 / p ^ 12) + 2 * E * L ≤ m / (4 * p ^ 12) := calc
    _ ≤ E * 1 + 2 * E * (3 * p) := by
      gcongr
      simpa using one_div_le_one_div_of_le (by norm_num) (b := p ^ 12) (one_le_pow₀ hp₁)
    _ ≤ E * (7 * p) := by nlinarith [mul_le_mul_of_nonneg_left hp₁ hE]
    _ ≤ (9 * m / p ^ 64) * (7 * p) := by gcongr
    _ = m * (63 * p / p ^ 64) := by ring
    _ ≤ m * (1 / (4 * p ^ 12)) := mul_le_mul_of_nonneg_left hcost hm
    _ = _ := by ring
  have hgood := mul_le_mul_of_nonneg_left (hε.trans hsmall) (sub_nonneg.mpr hEm)
  have he := mul_nonneg hE (by positivity : 0 ≤ 1 / (4 * p ^ 12))
  have hR' := mul_nonneg hE hR
  ring_nf at hpen hgood he hsep ⊢
  linarith

private theorem log2_le_self {x : ℝ} (hx : 0 < x) : QIT.log2 x ≤ x := by
  unfold QIT.log2
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  have h := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  nlinarith only [h, Real.log_two_lt_d9,
    mul_nonneg hx.le (show 0 ≤ Real.log 2 - 1/2 by linarith only [Real.log_two_gt_d9])]

theorem exceptional_bits_per_coordinate {p : ℝ} (hp : 2 ≤ p) :
    QIT.log2 p + 1 + QIT.log2 (p-1) ≤ 3*p := by
  linarith only [hp, log2_le_self (x := p) (by linarith),
    log2_le_self (x := p-1) (by linarith)]

end Nonadditivity.DeterministicCatalogue
