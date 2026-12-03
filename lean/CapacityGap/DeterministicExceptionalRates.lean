import CapacityGap.DeterministicExceptional
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Bit accounting for the deterministic catalogue, with separate code lengths. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- The local size cutoff makes twice the two-bit finite error at most 4/p^512. -/
theorem finite_size_error {p b : ℝ} (hp : 0 < p) (hb : p ^ 4096 ≤ b) :
    4 * b ^ (-(1 / 8 : ℝ)) ≤ 4 / p ^ 512 := by
  have hb₀ : 0 < b := (pow_pos hp _).trans_le hb
  have h : p ^ 512 ≤ b ^ (1 / 8 : ℝ) := calc
    _ = (p ^ (4096 : ℕ)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast_mul hp.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hb (by norm_num)
  rw [Real.rpow_neg hb₀.le, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h) (by norm_num)

/-- The exceptional systems and the finite-size correction together leave at
least a quarter of the good-coordinate shortfall on the whole catalogue. -/
theorem catalogue_rate_gap {p m E R L goodError rate : ℝ}
    (hp : 2 ≤ p) (hm : 0 ≤ m) (hE : 0 ≤ E) (hEm : E ≤ m)
    (hcount : E ≤ 9 * m / p ^ 2048) (hR : 0 ≤ R) (hL : L ≤ 3 * p)
    (hε : goodError ≤ 4 / p ^ 512)
    (hsep : rate ≤ (m - E) * (R - 1 / p ^ 128 + goodError) + 2 * E * L) :
    rate + m / (4 * p ^ 128) ≤ m * R := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 1 ≤ p := hp.trans' (by norm_num)
  have hsmall : 4 / p ^ 512 ≤ 1 / (4 * p ^ 128) := by
    have h : (16 : ℝ) ≤ p ^ 384 :=
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
           _ ≤ p ^ 4 := pow_le_pow_left₀ (by norm_num) hp _
           _ ≤ p ^ 384 := pow_le_pow_right₀ hp₁ (by norm_num)
    rw [show (512 : ℕ) = 128 + 384 by decide, pow_add]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left h (pow_pos hp₀ 128).le]
  have hcost : 63 * p / p ^ 2048 ≤ 1 / (2 * p ^ 128) := by
    have h : (126 : ℝ) ≤ p ^ 1919 :=
      calc (126 : ℝ) ≤ 2 ^ 7 := by norm_num
           _ ≤ p ^ 7 := pow_le_pow_left₀ (by norm_num) hp _
           _ ≤ p ^ 1919 := pow_le_pow_right₀ hp₁ (by norm_num)
    rw [show (2048 : ℕ) = (128 + 1) + 1919 by decide, pow_add, pow_succ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_pos (pow_pos hp₀ 128) hp₀).le]
  have hpen : E * (1 / p ^ 128) + 2 * E * L ≤ m / (2 * p ^ 128) := calc
    _ ≤ E * 1 + 2 * E * (3 * p) := by
      gcongr
      simpa using one_div_le_one_div_of_le (by norm_num) (b := p ^ 128) (one_le_pow₀ hp₁)
    _ ≤ E * (7 * p) := by nlinarith [mul_le_mul_of_nonneg_left hp₁ hE]
    _ ≤ (9 * m / p ^ 2048) * (7 * p) := by gcongr
    _ = m * (63 * p / p ^ 2048) := by ring
    _ ≤ m * (1 / (2 * p ^ 128)) := mul_le_mul_of_nonneg_left hcost hm
    _ = _ := by ring
  have hgood := mul_le_mul_of_nonneg_left (hε.trans hsmall) (sub_nonneg.mpr hEm)
  have he := mul_nonneg hE (by positivity : 0 ≤ 1 / (4 * p ^ 128))
  have hR' := mul_nonneg hE hR
  ring_nf at hpen hgood he hsep ⊢
  linarith

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

/-- An estimate at independently chosen positive blocklengths passes to the
sum of the two regularized Holevo capacities. Index zero denotes one use. -/
theorem regularized_gap_of_independent_lengths (P Q : FiniteQuantumChannel)
    {gap bell : ℝ}
    (h : ∀ r s, normalizedPowerHolevo P.channel r +
      normalizedPowerHolevo Q.channel s + gap ≤ bell) :
    P.regularizedHolevo + Q.regularizedHolevo + gap ≤ bell := by
  have hQ (r : ℕ) : Q.regularizedHolevo ≤ bell - gap - normalizedPowerHolevo P.channel r := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨s, rfl⟩
    linarith [h r s]
  have hP : P.regularizedHolevo ≤ bell - gap - Q.regularizedHolevo := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨r, rfl⟩
    linarith [hQ r]
  linarith

private theorem log2_le_self {x : ℝ} (hx : 0 < x) : QIT.log2 x ≤ x := by
  unfold QIT.log2
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
  have h := Real.log_le_sub_one_of_pos (half_pos hx)
  rw [Real.log_div hx.ne' (by norm_num)] at h
  nlinarith only [h, Real.log_two_lt_d9,
    mul_nonneg hx.le (show 0 ≤ Real.log 2 - 1/2 by linarith only [Real.log_two_gt_d9])]

/-- The good-block entropy estimate and the count of exceptional coordinates
imply the stated gap for actual Kraus channels, after both regularizations.
The dimension hypothesis counts the full flagged exceptional outputs. -/
theorem catalogue_capacity_gap_of_good_blocks (Pbad Pgood Qbad Qgood : FiniteQuantumChannel)
    {p m E R goodError : ℝ} (hp : 2 ≤ p) (hm : 0 ≤ m) (hE : 0 ≤ E) (hEm : E ≤ m)
    (hcount : E ≤ 9 * m / p ^ 2048) (hR : 0 ≤ R) (hε : goodError ≤ 4 / p ^ 512)
    (hdim : QIT.log2 (Fintype.card Pbad.Output) + QIT.log2 (Fintype.card Qbad.Output)
      ≤ E * (QIT.log2 p + 1 + QIT.log2 (p - 1)))
    (hgood : ∀ r s, normalizedPowerHolevo Pgood.channel r +
      normalizedPowerHolevo Qgood.channel s ≤ (m - E) * (R - 1 / p ^ 128 + goodError)) :
    (Operational.tensorChannel Pbad Pgood).regularizedHolevo +
      (Operational.tensorChannel Qbad Qgood).regularizedHolevo + m / (4 * p ^ 128) ≤ m * R := by
  apply regularized_gap_of_independent_lengths
  intro r s
  have hL : QIT.log2 p + 1 + QIT.log2 (p - 1) ≤ 3 * p := by
    linarith only [hp, log2_le_self (x := p) (by linarith),
      log2_le_self (x := p - 1) (by linarith)]
  apply catalogue_rate_gap hp hm hE hEm hcount hR hL hε
  change normalizedPowerHolevo (Pbad.channel.tensor Pgood.channel) r +
    normalizedPowerHolevo (Qbad.channel.tensor Qgood.channel) s ≤ _
  linarith only [normalized_tensor_le_good_add_two_log_card Pbad.channel Pgood.channel r,
    normalized_tensor_le_good_add_two_log_card Qbad.channel Qgood.channel s, hgood r s, hdim]

end Nonadditivity.DeterministicCatalogue
