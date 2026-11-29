import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The point at which the two individual moment bounds meet the Bell rate. -/
namespace Nonadditivity.Contact

/-- The normalized Bernoulli divergence in nats. -/
noncomputable def binaryKL (v w : ℝ) : ℝ :=
  v * Real.log (v / w) + (1-v) * Real.log ((1-v)/(1-w))

/-- A sharp comparison with every competing tilt. The proof uses the tangent
bound on the logarithm and a two-dimensional Cauchy–Schwarz identity. -/
theorem optimalTilt (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1) :
    let v := u*(1+k*u)/(1+k*u^2)
    ∀ w : ℝ, 0 < w → w < 1 →
      binaryKL v u + Real.log (1+k*u^2)/2 ≤ binaryKL v w + Real.log (1+k*w^2)/2 := by
  let v := u*(1+k*u)/(1+k*u^2)
  change ∀ w : ℝ, 0 < w → w < 1 → _
  intro w hw hw'
  have hD : 0 < 1+k*u^2 := by positivity
  have hE : 0 < 1+k*w^2 := by positivity
  have hv : 0 < v := div_pos (mul_pos hu (by positivity)) hD
  have hc : 1-v = (1-u)/(1+k*u^2) := by dsimp [v]; field_simp; ring
  have hv' : 0 < 1-v := hc ▸ div_pos (sub_pos.mpr hu') hD
  let t := (1+k*u*w)/(1+k*u^2)
  have ht : 0 < t := div_pos (by positivity) hD
  have ha := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (div_pos hw hu) ht)) hv.le
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (div_pos (sub_pos.mpr hw') (sub_pos.mpr hu')) ht)) hv'.le
  have avg : v * ((w/u)/t-1) + (1-v) * (((1-w)/(1-u))/t-1) = 0 := by
    rw [hc]
    dsimp [v,t]
    field_simp [hu.ne', (sub_pos.mpr hu').ne', hD.ne', (by positivity : (1+k*u*w:ℝ) ≠ 0)]
    ring
  have hs : t^2 ≤ (1+k*w^2)/(1+k*u^2) := by
    dsimp [t]
    field_simp
    nlinarith only [mul_nonneg hk (sq_nonneg (w-u))]
  have htlog := Real.log_le_log (pow_pos ht 2) hs
  rw [Real.log_pow, Real.log_div hE.ne' hD.ne'] at htlog
  rw [Real.log_div (div_pos hw hu).ne' ht.ne', Real.log_div hw.ne' hu.ne'] at ha
  rw [Real.log_div (div_pos (sub_pos.mpr hw') (sub_pos.mpr hu')).ne' ht.ne',
    Real.log_div (sub_pos.mpr hw').ne' (sub_pos.mpr hu').ne'] at hb
  change binaryKL v u + _ ≤ binaryKL v w + _
  simp only [binaryKL, Real.log_div hv.ne' hu.ne', Real.log_div hv.ne' hw.ne',
    Real.log_div hv'.ne' (sub_pos.mpr hu').ne', Real.log_div hv'.ne' (sub_pos.mpr hw').ne']
  norm_num1 at htlog
  linarith only [ha, hb, avg, htlog]

/-- At the optimum the two individual ceiling terms add exactly to the Bell
rate per coordinate. A strict gap requires extra information on an individual
channel. -/
theorem bellContact (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1) :
    let v := u*(1+k*u)/(1+k*u^2)
    binaryKL v u + Real.log (1+k*u^2)/2 + Real.log (1+k*u^2)/2 = v * Real.log (1+k*u) := by
  let v := u*(1+k*u)/(1+k*u^2)
  change binaryKL v u + _ + _ = v * _
  have hD : 0 < 1+k*u^2 := by positivity
  have hK : 0 < 1+k*u := by positivity
  have ha : v/u = (1+k*u)/(1+k*u^2) := by dsimp [v]; field_simp
  have hb : (1-v)/(1-u) = 1/(1+k*u^2) := by
    dsimp [v]
    field_simp [(sub_pos.mpr hu').ne']
    ring
  rw [binaryKL, ha, hb, Real.log_div hK.ne' hD.ne', Real.log_div one_ne_zero hD.ne', Real.log_one]
  ring

end Nonadditivity.Contact
