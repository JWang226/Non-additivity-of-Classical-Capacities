import CapacityGap.QualitativeParameters
import QIT.Information.Entropy.Entropy

/-! Rate and collision estimates for the linear Bell code in Corollary 2.
All communication rates in the statements use bits. -/
noncomputable section
namespace Nonadditivity.OneShotParameters

/-- Dimension over the prime field of the message space. -/
def dimension (p m : ℕ) (retention W g : ℝ) : ℕ :=
  ⌊(m:ℝ)*(retention*W-g/2)/QIT.log2 p⌋₊

private theorem log2_pos {p : ℕ} (hp : 2 ≤ p) : 0 < QIT.log2 p := by
  have h : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact div_pos (Real.log_pos h) (Real.log_pos one_lt_two)

/-- Rounding down loses at most the number of bits in one field symbol. -/
theorem dimension_rate (p m : ℕ) (hp : 2 ≤ p) (l W g : ℝ) :
    (m:ℝ)*(l*W-g/2)-QIT.log2 p ≤ (dimension p m l W g : ℝ)*QIT.log2 p := by
  have lower := Nat.lt_floor_add_one ((m:ℝ)*(l*W-g/2)/QIT.log2 p)
  change _ < (dimension p m l W g : ℝ) + 1 at lower
  have h := (div_lt_iff₀ (log2_pos hp)).mp lower
  linarith

/-- Each wrong field message has collision probability `(k/p)^t` conditional
on a mask retaining `t` coordinates. The typical-mask cutoff leaves a
quarter of the per-coordinate gap in the exponent after the union bound. -/
theorem typical_collisions (p k m t : ℕ) (hp : 2 ≤ p) (hk : 0 < k)
    (l W g : ℝ) (hW : W = QIT.log2 ((p:ℝ)/k)) (hpos : 0 < W)
    (rate : g/2 ≤ l*W) (typical : (m:ℝ)*(l-g/(4*W)) ≤ t) :
    ((p^(dimension p m l W g)-1 : ℕ):ℝ)*((k:ℝ)/p)^t ≤
      (2:ℝ)^(-(m:ℝ)*g/4) := by
  let j := dimension p m l W g
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have kk : (0:ℝ) < k := by exact_mod_cast hk
  have logPos := log2_pos hp
  have floor := Nat.floor_le (div_nonneg
    (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr rate)) logPos.le)
  change (j:ℝ) ≤ (m:ℝ)*(l*W-g/2)/QIT.log2 p at floor
  have jbits := (le_div_iff₀ logPos).mp floor
  have keep := mul_le_mul_of_nonneg_right typical hpos.le
  have identity : (m:ℝ)*(l-g/(4*W))*W = (m:ℝ)*(l*W-g/4) := by
    field_simp [hpos.ne']
  rw [identity] at keep
  have bits : (j:ℝ)*QIT.log2 p-(t:ℝ)*W ≤ -(m:ℝ)*g/4 := by linarith only [jbits,keep]
  have base := mul_le_mul_of_nonneg_left bits (Real.log_pos one_lt_two).le
  have logP : Real.log 2 * QIT.log2 p = Real.log p := by
    unfold QIT.log2
    field_simp [(Real.log_pos one_lt_two).ne']
  have logNoise : Real.log ((k:ℝ)/p) = -(Real.log 2 * W) := by
    rw [hW, QIT.log2,Real.log_div kk.ne' pp.ne',Real.log_div pp.ne' kk.ne']
    field_simp [(Real.log_pos one_lt_two).ne']
    ring
  have smaller : ((p^j-1 : ℕ):ℝ) ≤ (p:ℝ)^j := by
    exact_mod_cast (Nat.sub_le (p^j) 1)
  change ((p^j-1 : ℕ):ℝ)*((k:ℝ)/p)^t ≤ _
  apply (mul_le_mul_of_nonneg_right smaller (pow_nonneg (div_nonneg kk.le pp.le) _)).trans
  rw [←Real.log_le_log_iff (mul_pos (pow_pos pp _) (pow_pos (div_pos kk pp) _))
    (Real.rpow_pos_of_pos (by norm_num) _),Real.log_mul (pow_pos pp _).ne'
      (pow_pos (div_pos kk pp) _).ne',Real.log_pow,Real.log_pow,
      Real.log_rpow (by norm_num : (0:ℝ)<2),logNoise,←logP]
  linarith only [base]

/-- Both positivity conditions needed for the field-code dimension follow
from the manuscript's catalogue parameters. -/
theorem catalogue_parameters {p : ℕ} [Fact p.Prime] (q : QualitativeParameters.Bounds p)
    (big : 10^8 ≤ Real.log (p:ℝ)) :
    let W := QIT.log2 ((p:ℝ)/Nat.sqrt p)
    let g := 1/(2*(p:ℝ)^12)
    0 < W ∧ g/2 ≤ q.l*W := by
  intro W g
  have hrate := q.rate
  rw [q.L_eq,q.theta_eq,q.root_eq] at hrate
  have wLarge : 1 ≤ W := by
    change 1 ≤ Real.log ((p:ℝ)/Nat.sqrt p)/Real.log 2
    apply (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
    linarith only [hrate,big,Real.log_two_lt_d9]
  have pp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have gp : g ≤ 1/2 := by
    change 1/(2*(p:ℝ)^12) ≤ 1/2
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [one_le_pow₀ pp (n:=12)]
  refine ⟨lt_of_lt_of_le zero_lt_one wLarge, ?_⟩
  have retain := mul_le_mul_of_nonneg_left wLarge (by linarith only [q.retention_lo] : 0 ≤ q.l)
  linarith only [retain,q.retention_lo,gp]

end Nonadditivity.OneShotParameters
