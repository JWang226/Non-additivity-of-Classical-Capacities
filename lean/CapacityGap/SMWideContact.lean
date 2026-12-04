import CapacityGap.SMFiniteContact

/-! Finite entropy secants for the narrower density interval of the revised manuscript. -/
noncomputable section
namespace Nonadditivity.SMFiniteContact
open Contact MaskDerivative PhysicalSprinkling

/-- On the contact interval the curvature of binary relative entropy in bits is
at most 5.84. Subtracting it from the quadratic leaves a convex function with
a horizontal tangent at the reference density. -/
theorem wide_bernoulli_quadratic {v l : ℝ} (hv : v ∈ Set.Icc 0.45 0.55)
    (hl : l ∈ Set.Icc 0.45 0.55) :
    binaryKL v l / Real.log 2 ≤ 2.92*(v-l)^2 := by
  let domain : Set ℝ := Set.Icc 0.45 0.55
  let c := 2.92 * Real.log 2
  let gap (x : ℝ) := c*(x-l)^2 -
    (x*(Real.log x-Real.log l)+(1-x)*(Real.log (1-x)-Real.log (1-l)))
  let slope (x : ℝ) := 2*c*(x-l) -
    ((Real.log x-Real.log l)-(Real.log (1-x)-Real.log (1-l)))
  have derivGap (x : ℝ) (hx : x ∈ domain) : HasDerivAt gap (slope x) x := by
    have xpos : 0 < x := by linarith [hx.1]
    have ypos : 0 < 1-x := by linarith [hx.2]
    dsimp [gap, slope]
    convert (((hasDerivAt_id x).sub_const l).pow 2 |>.const_mul c).sub
      (((hasDerivAt_id x).mul ((Real.hasDerivAt_log xpos.ne').sub_const _)).add
        (((hasDerivAt_id x).const_sub 1).mul
          ((((hasDerivAt_id x).const_sub 1).log ypos.ne').sub_const _))) using 1
    simp [id]
    field_simp
    ring
  have derivSlope (x : ℝ) (hx : x ∈ domain) :
      HasDerivAt slope (2*c - 1/(x*(1-x))) x := by
    have xpos : 0 < x := by linarith [hx.1]
    have ypos : 0 < 1-x := by linarith [hx.2]
    dsimp [slope]
    convert (((hasDerivAt_id x).sub_const l).const_mul (2*c)).sub
      (((Real.hasDerivAt_log xpos.ne').sub_const _).sub
        ((((hasDerivAt_id x).const_sub 1).log ypos.ne').sub_const _)) using 1
    simp [id]
    field_simp
    ring
  have cv : ConvexOn ℝ domain gap := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (derivGap x hx).continuousAt.continuousWithinAt)
      (fun x hx => (derivGap x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (derivSlope x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    obtain ⟨lo, hi⟩ := (interior_subset hx : x ∈ domain)
    have bound : 0.2475 ≤ x*(1-x) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < x*(1-x))).2
    dsimp [c]
    nlinarith only [mul_nonneg (show 0 ≤ Real.log 2-0.693 by linarith [Real.log_two_gt_d9])
      (show 0 ≤ x*(1-x) by linarith), bound]
  have flat : HasDerivAt gap 0 l := by simpa [slope] using derivGap l hl
  have minGap : gap l ≤ gap v := by
    rcases lt_trichotomy l v with h | rfl | h
    · have tangent := cv.le_slope_of_hasDerivAt hl hv h flat
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at tangent
      linarith
    · rfl
    · have tangent := cv.slope_le_of_hasDerivAt hv hl h flat
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at tangent
      linarith
  have vl : 0 < v := by linarith [hv.1]
  have vr : 0 < 1-v := by linarith [hv.2]
  have ll : 0 < l := by linarith [hl.1]
  have lr : 0 < 1-l := by linarith [hl.2]
  rw [div_le_iff₀ (Real.log_pos one_lt_two), binaryKL, Real.log_div vl.ne' ll.ne',
    Real.log_div vr.ne' lr.ne']
  simp [gap,c] at minGap
  linarith only [minGap]

/-- The two finite secants from the contact bound, for any admissible step and any
finite deficit, including zero. Both estimates use the same function and tangent. -/
theorem wide_secants (h : ℝ → ℝ) {l rate ceiling η θ : ℝ}
    (hl : l ∈ Set.Icc (1/2) 0.5001) (hη : 0 < η) (hη' : η ≤ 0.05)
    (hθ : 0 < θ) (hr : l+2*θ ≤ 0.55)
    (cv : ConvexOn ℝ (Set.Icc 0 1) h) (hd : DifferentiableAt ℝ h l)
    (contact : ∀ v ∈ Set.Icc (0.45:ℝ) 0.55,
      h v ≤ ceiling+(v-l)*rate+binaryKL v l/Real.log 2) :
    let δ := ceiling-h l
    rate-2.92*η-δ/η ≤ deriv h l ∧
      h (l+2*θ)-h (l+θ) ≤ θ*rate+11.68*θ^2+δ+θ*(2.92*η+δ/η) := by
  intro δ
  obtain ⟨lo, hi⟩ := hl
  have ll : l ∈ Set.Icc (0.45:ℝ) 0.55 := ⟨by linarith, by linarith⟩
  have mid : l ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have quadratic (v : ℝ) (hv : v ∈ Set.Icc (0.45:ℝ) 0.55) :
      h v ≤ ceiling+(v-l)*rate+2.92*(v-l)^2 :=
    (contact v hv).trans (add_le_add_right (wide_bernoulli_quadratic hv ll) _)
  have left := quadratic (l-η) ⟨by linarith, by linarith⟩
  have leftSlope := cv.slope_le_deriv (x := l-η) ⟨by linarith, by linarith⟩ mid (by linarith) hd
  rw [slope_def_field, show l-(l-η)=η by ring, div_le_iff₀ hη] at leftSlope
  have lower : rate-2.92*η-δ/η ≤ deriv h l := by
    apply (mul_le_mul_iff_of_pos_right hη).mp
    dsimp [δ]
    field_simp
    nlinarith only [left,leftSlope]
  have tangent := cv.deriv_le_slope mid (y := l+θ) ⟨by linarith,by linarith⟩ (by linarith) hd
  rw [slope_def_field, add_sub_cancel_left, le_div_iff₀ hθ] at tangent
  have right := quadratic (l+2*θ) ⟨by linarith,hr⟩
  dsimp only [δ] at lower ⊢
  refine ⟨lower,?_⟩
  nlinarith only [right,tangent,mul_le_mul_of_nonneg_left lower hθ.le]

end Nonadditivity.SMFiniteContact
