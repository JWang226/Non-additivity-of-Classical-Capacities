import CapacityGap.Contact
import CapacityGap.MaskDerivative

/-! A single radial tilt gives a quadratic upper tangent at the Bell
contact. Together with physical convexity it controls the eligible-site
entropy increment with explicit error independent of the blocklength. -/
noncomputable section
namespace Nonadditivity.MaskContact
open Contact

theorem kl_quadratic {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) :
    binaryKL a b ≤ (a-b)^2/(b*(1-b)) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hb)) ha.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr ha') (sub_pos.mpr hb'))) (sub_nonneg.mpr ha'.le)
  calc
    _ ≤ a*(a/b-1) + (1-a)*((1-a)/(1-b)-1) := add_le_add h₁ h₂
    _ = _ := by field_simp [hb.ne', (sub_pos.mpr hb').ne']; ring

theorem fixed_tilt_tangent (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1) :
    let v₀ := u*(1+k*u)/(1+k*u^2)
    ∀ v : ℝ, 0 < v → v < 1 →
      binaryKL v u - binaryKL v₀ u ≤
        (v-v₀)*Real.log (1+k*u) + (v-v₀)^2/(v₀*(1-v₀)) := by
  let l := u*(1+k*u)/(1+k*u^2)
  have hD : 0 < 1+k*u^2 := by positivity
  have hK : 0 < 1+k*u := by positivity
  have hl : 0 < l := div_pos (mul_pos hu hK) hD
  have hl' : 1-l = (1-u)/(1+k*u^2) := by dsimp [l]; field_simp; ring
  have hc : 0 < 1-l := hl' ▸ div_pos (sub_pos.mpr hu') hD
  have lr : l/u = (1+k*u)/(1+k*u^2) := by dsimp [l]; field_simp
  have cr : (1-l)/(1-u) = 1/(1+k*u^2) := by rw [hl']; field_simp [(sub_pos.mpr hu').ne']
  have odds : Real.log l - Real.log u - (Real.log (1-l) - Real.log (1-u)) = Real.log (1+k*u) := by
    rw [← Real.log_div hl.ne' hu.ne', ← Real.log_div hc.ne' (sub_pos.mpr hu').ne',
      lr, cr, Real.log_div hK.ne' hD.ne', Real.log_div one_ne_zero hD.ne', Real.log_one]
    ring
  change ∀ v : ℝ, 0 < v → v < 1 → binaryKL v u - binaryKL l u ≤
    (v-l)*Real.log (1+k*u) + (v-l)^2/(l*(1-l))
  intro v hv hv'
  have exact_id : binaryKL v u - binaryKL l u = (v-l)*Real.log (1+k*u) + binaryKL v l := by
    rw [← odds]
    simp only [binaryKL, Real.log_div hv.ne' hu.ne', Real.log_div hl.ne' hu.ne',
      Real.log_div (sub_pos.mpr hv').ne' (sub_pos.mpr hu').ne',
      Real.log_div hc.ne' (sub_pos.mpr hu').ne', Real.log_div hv.ne' hl.ne',
      Real.log_div (sub_pos.mpr hv').ne' hc.ne']
    ring
  rw [exact_id]
  linarith only [kl_quadratic hv hv' hl (by linarith only [hc])]

/-- A deficit within δ of the contact and a radial slack η force its actual
derivative to be within (δ+η)/z + Cz of the tangent slope, in both directions. -/
theorem derivative_bounds (a : ℝ → ℝ) {l z θ C B δ η : ℝ} (hz : 0 < z)
    (hl : 0 ≤ l-z) (hr : l+z ≤ 1) (cv : ConvexOn ℝ (Set.Icc 0 1) a)
    (diff : DifferentiableAt ℝ a l) (contact : B-δ ≤ a l)
    (left : a (l-z) ≤ B-z*θ+C*z^2+η) (right : a (l+z) ≤ B+z*θ+C*z^2+η) :
    θ - ((δ+η)/z + C*z) ≤ deriv a l ∧ deriv a l ≤ θ + ((δ+η)/z+C*z) := by
  have l₀ : l ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have L := cv.slope_le_deriv (x := l-z) (y := l) ⟨hl,by linarith⟩ l₀ (by linarith) diff
  have R := cv.deriv_le_slope (x := l) (y := l+z) l₀ ⟨by linarith,hr⟩ (by linarith) diff
  rw [slope_def_field, show l-(l-z)=z by ring, div_le_iff₀ hz] at L
  rw [slope_def_field, show l+z-l=z by ring, le_div_iff₀ hz] at R
  constructor
  · apply (mul_le_mul_iff_of_pos_right hz).mp
    field_simp [hz.ne']; nlinarith only [L,contact,left]
  · apply (mul_le_mul_iff_of_pos_right hz).mp
    field_simp [hz.ne']; nlinarith only [R,contact,right]

end Nonadditivity.MaskContact
