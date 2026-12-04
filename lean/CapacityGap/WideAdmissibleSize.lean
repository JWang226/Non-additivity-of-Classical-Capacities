import CapacityGap.WideAdmissibleEstimates
import CapacityGap.CatalogueWideWidths
import CapacityGap.CatalogueCharacteristic
import CapacityGap.CatalogueSharpMoment

/-! An explicit sufficient size for the fixed-form theorem and its probability estimate. -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open Dilation DeterministicCatalogue QualitativeParameters

/-- At this width, the stronger norm test implies the all-blocklength single
moment bound, and its error is already smaller than half the mask margin. -/
theorem wide_form_size {p m : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) (size : p^16 ≤ m) :
    2*sharpHalfWidth p ≤ m ∧ 4*Real.log p/Real.sqrt m ≤ (m:ℝ)^(-(1/8:ℝ)) ∧
    (m:ℝ)^(-(1/8:ℝ)) ≤ Real.log 2/(2*(p:ℝ))/2 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp := Real.log_le_sub_one_of_pos hp
  have p8 : (8:ℝ) ≤ p := by linarith only [lp,big]
  have pm : (p:ℝ)^16 ≤ m := by exact_mod_cast size
  have mp : (0:ℝ) < m := (pow_pos hp 16).trans_le pm
  have room : p^2 < p^16 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by decide)
  refine ⟨(wide_width_range big).1.trans (by omega),?_,?_⟩
  · have scale := Real.rpow_le_rpow (pow_nonneg hp.le 16) pm (by norm_num : (0:ℝ)≤3/8)
    rw [←Real.rpow_natCast_mul hp.le] at scale
    norm_num at scale
    have h6 := pow_le_pow_right₀ (by linarith : (1:ℝ)≤p) (by decide : 2≤6)
    have coeff : 4*Real.log p ≤ (m:ℝ)^(3/8:ℝ) := by
      apply le_trans _ scale
      nlinarith only [lp,h6,sq_nonneg ((p:ℝ)-2)]
    apply (div_le_div_of_nonneg_right coeff (Real.sqrt_nonneg (m:ℝ))).trans_eq
    rw [Real.sqrt_eq_rpow,←Real.rpow_sub mp]
    norm_num
  · have scale := Real.rpow_le_rpow (pow_nonneg hp.le 16) pm (by norm_num : (0:ℝ)≤1/8)
    rw [←Real.rpow_natCast_mul hp.le] at scale
    norm_num at scale
    rw [Real.rpow_neg mp.le]
    apply (inv_anti₀ (pow_pos hp 2) scale).trans
    rw [←one_div,div_div,div_le_div_iff₀ (pow_pos hp 2) (by positivity)]
    have c : 4 ≤ Real.log 2*(p:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left p8 (Real.log_pos one_lt_two).le, Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right c hp.le]

/-- A nonsingular form passing the sharper one-block norm test and the other
two physical tests is admissible in the sense of the single-form theorem. -/
theorem wide_admissible_of_tests {p m : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (size : p^16 ≤ m) (J : Forms p m) (q : Bounds p)
    (reg : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥) (ok : CurrentPasses q.u q.l J) :
    WideAdmissible J := by
  obtain ⟨X⟩ := finite_representation J (odd_characteristic big) reg
  refine (wide_estimates J q).2 ⟨reg,⟨X,?_⟩,ok.2⟩
  intro n ρ
  have positive := (pow_pos (Fact.out : p.Prime).pos 16).trans_le size
  have bound := sharp_product_moment (fun _ : Fin (n+1) => J) (fun _ => X)
    (odd_characteristic big) q positive (fun _ => ok.1) ρ
  apply bound.trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  dsimp only [dilationCeiling]
  linarith only [(wide_form_size big size).2.1]

end Nonadditivity.NonadditiveAdmissibility
