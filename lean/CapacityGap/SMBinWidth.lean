import CapacityGap.Affinity
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit spectral-bin width in bits for the single-coordinate test of SM Lemma S9. -/
noncomputable section
namespace Nonadditivity.SMBinWidth

/-- Jensen remainder for the half moment of a log-ratio mismatch in bits. -/
def defect (x : ℝ) := Real.exp (Real.log 2 * x / 2) - 1 - Real.log 2 * x / 2

private theorem quadratic_bound {x : ℝ} (hx : -1 ≤ x) : x^2 ≤ 25 * defect x := by
  let a := Real.log 2 / 2
  let y := a*x
  have ha : (0.345 : ℝ) ≤ a := by dsimp [a]; linarith [Real.log_two_gt_d9]
  have ha' : a ≤ 0.35 := by dsimp [a]; linarith [Real.log_two_lt_d9]
  have hy : -0.35 ≤ y := by dsimp [y]; nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ x+1 by linarith)]
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1+y/4 by linarith)
    (show 1+y/4 ≤ Real.exp (y/4) by linarith only [Real.add_one_le_exp (y/4)]) 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  rw [show (4:ℝ)*(y/4) = y by ring] at hpow
  have quad : (0.35:ℝ)*y^2 ≤ Real.exp y-1-y := by
    nlinarith only [hpow, mul_nonneg (show 0 ≤ y+0.35 by linarith) (sq_nonneg y), sq_nonneg (y^2)]
  have hcoeff : 1 ≤ 25*(0.35:ℝ)*a^2 := by nlinarith [sq_nonneg (a-0.345)]
  change x^2 ≤ 25*(Real.exp (Real.log 2*x/2)-1-Real.log 2*x/2)
  rw [show Real.log 2*x/2 = y by dsimp [y,a]; ring]
  have := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg x)
  dsimp [y] at quad ⊢
  nlinarith only [quad, this]

/-- Global clipped quadratic lower bound, including the negative tail. -/
theorem clipped_sq (x : ℝ) : (min |x| 1)^2 ≤ 25 * defect x := by
  by_cases hx : -1 ≤ x
  · exact (pow_le_pow_left₀ (le_min (abs_nonneg x) zero_le_one) (min_le_left ..) 2).trans
      ((sq_abs x).le.trans (quadratic_bound hx))
  have h := quadratic_bound (x := -1) le_rfl
  let v := Real.log 2 * (-1) / 2
  let u := Real.log 2 * x / 2
  have huv : u ≤ v := by
    dsimp [u,v]
    nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      (show 0 ≤ -1-x by linarith)]
  have hv : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [v]; linarith [Real.log_two_gt_d9])
  have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-v)) (Real.exp_pos v).le
  rw [← Real.exp_add, show v+(u-v)=u by ring] at H
  change (-1:ℝ)^2 ≤ 25*(Real.exp v-1-v) at h
  change _ ≤ 25*(Real.exp u-1-u)
  rw [min_eq_right (by rw [abs_of_neg (show x < 0 by linarith)]; linarith : (1:ℝ) ≤ |x|)]
  nlinarith only [h,H,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr huv)]

/-- This is max(1/m, (25 Δ)^(1/4)), with the fourth root written as two square roots. -/
def width (m : ℕ) (Δ : ℝ) := max (m:ℝ)⁻¹ (Real.sqrt (Real.sqrt (25*Δ)))

/-- Expected same-bin probability averaged over a uniform offset, for the
normalized joint law of the mask, omitted coordinate and spectral pair.
The width depends only on the size and the common upper bound on the mean defect. -/
theorem mean_match {I : Type*} [Fintype I] (w ξ : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) {m : ℕ} (hm : 0 < m) {Δ : ℝ}
    (hd : ∑ i, w i * defect (ξ i) ≤ Δ) (hsmall : width m Δ ≤ 1) :
    1 - width m Δ ≤ ∑ i, w i * max (1 - |ξ i| / width m Δ) 0 := by
  let t i := min |ξ i| 1
  let μ := ∑ i, w i * t i
  let ε := width m Δ
  have hε : 0 < ε := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hm)) (le_max_left ..)
  have second := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (clipped_sq (ξ i)) (hw i)
  have hsecond : ∑ i, w i * (t i)^2 ≤ 25 * Δ := by
    calc
      _ ≤ ∑ i, w i * (25 * defect (ξ i)) := second
      _ = 25 * ∑ i, w i * defect (ξ i) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := by linarith
  have var := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (sq_nonneg (t i - μ))
  have expand (i : I) : w i * (t i - μ)^2 = w i * (t i)^2 - w i * t i * (2*μ) + w i * μ^2 := by ring
  simp_rw [expand] at var
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hn] at var
  change 0 ≤ (∑ i, w i * (t i)^2) - μ*(2*μ) + 1*μ^2 at var
  have hΔ : 0 ≤ 25*Δ := (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg (t i))).trans hsecond
  have hroot : Real.sqrt (25*Δ) ≤ ε^2 := by
    have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (m:ℝ)⁻¹ (Real.sqrt (Real.sqrt (25*Δ)))) 2
    rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at H
  have hμ : μ ≤ ε^2 := le_trans (Real.le_sqrt_of_sq_le (by nlinarith only [hsecond,var])) hroot
  have lower (i : I) : 1-t i/ε ≤ max (1-|ξ i|/ε) 0 := by
    by_cases h : |ξ i| ≤ 1
    · simp [t, min_eq_left h]
    · rw [show t i = 1 from min_eq_right (le_of_not_ge h)]
      exact le_trans (sub_nonpos.mpr ((le_div_iff₀ hε).mpr (by simpa [ε] using hsmall))) (le_max_right ..)
  calc
    1-ε ≤ 1-μ/ε := by have := (div_le_iff₀ hε).mpr (show μ ≤ ε*ε by simpa [sq] using hμ); linarith
    _ = ∑ i, w i * (1-t i/ε) := by
      simp only [mul_sub, mul_one, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div, hn, μ]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) (hw i)

/-- The same width tends to zero along any sequence covered by the uniform
mean defect bound, including sequences with zero defect. -/
theorem width_vanish {m : ℕ → ℕ} {Δ : ℕ → ℝ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hd : Filter.Tendsto Δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => width (m n) (Δ n)) Filter.atTop (nhds 0) := by
  have hi : Filter.Tendsto (fun n => (m n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
  have hs := ((hd.const_mul 25).sqrt).sqrt
  simpa [width, Function.comp_def] using hi.max hs

open Affinity Entropy
open scoped MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Born probability of the ordered eigenvalue pair of the restored and masked states. -/
def pairMass (a b : DensityMatrix d) (r : d × d) : ℝ :=
  a.weights r.1 * mix (basis a) (basis b) r.1 r.2

private theorem pairMass_sum (a b : DensityMatrix d) : ∑ r, pairMass a b r = 1 := by
  simp only [Fintype.sum_prod_type, pairMass, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]

/-- Centering by log₂ K gives the bit mismatch used in (S15).
Pairs off positive support have zero Born mass under domination. -/
def mismatch (a b : DensityMatrix d) (K : ℝ) (r : d × d) : ℝ :=
  (Real.log (a.weights r.1) - Real.log (b.weights r.2) - Real.log K) / Real.log 2

/-- Finite upper bound on the mean defect, directly from relative entropy
and the sandwiched collision quantity, as in (S15). -/
theorem spectral_defect (a b : DensityMatrix d) (K : ℝ) {M : ℝ} (hd : a.matrix ≤ M • b.matrix) :
    ∑ r, pairMass a b r * defect (mismatch a b K r) ≤
      Real.exp (-Real.log K/2) * Real.sqrt (collision a b) - 1 -
        (relativeEntropy a b - Real.log K)/2 := by
  let F := Real.exp (-Real.log K/2)
  let v (r : d × d) := Real.log (a.weights r.1) - Real.log (b.weights r.2)
  have term (r : d × d) : pairMass a b r * defect (mismatch a b K r) =
      F*(pairMass a b r * Real.exp (v r/2)) - pairMass a b r -
      (pairMass a b r*v r - pairMass a b r*Real.log K)/2 := by
    have shift : Real.log 2 * mismatch a b K r / 2 = -Real.log K/2 + v r/2 := by
      unfold mismatch v
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      ring
    rw [defect, shift, Real.exp_add]
    dsimp [F]
    ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, pairMass_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, pairMass_sum, one_mul]
  have he : ∑ r, pairMass a b r * Real.exp (v r/2) = halfMoment a b := by rw [Fintype.sum_prod_type]; rfl
  have hv : ∑ r, pairMass a b r * v r = relativeEntropy a b := by
    rw [Fintype.sum_prod_type, relativeEntropy_pairs]; rfl
  rw [he,hv]
  have := mul_le_mul_of_nonneg_left (positive_half_collision a b hd) (Real.exp_pos (-Real.log K/2)).le
  dsimp [F]
  linarith

/-- Uniform bin-match bound for any normalized law of mask/omitted-site pairs.
The hypothesis bounds the averaged collision and relative entropy of the
actual states; the spectral defect and its probability law are derived. -/
theorem spectral_mean_match {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (a b : I → DensityMatrix d) {K : ℝ} (_hK : 0 < K)
    (dom : ∀ i, ∃ M : ℝ, (a i).matrix ≤ M • (b i).matrix)
    {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hsmall : width m Δ ≤ 1)
    (hd : ∑ i, w i * (Real.exp (-Real.log K/2) * Real.sqrt (collision (a i) (b i)) - 1 -
      (relativeEntropy (a i) (b i) - Real.log K)/2) ≤ Δ) :
    1-width m Δ ≤ ∑ i, w i * ∑ r, pairMass (a i) (b i) r *
      max (1 - |mismatch (a i) (b i) K r| / width m Δ) 0 := by
  let weight (j : I × (d × d)) := w j.1 * pairMass (a j.1) (b j.1) j.2
  have pos (j) : 0 ≤ weight j := mul_nonneg (hw _) (mul_nonneg ((a _).weights_nonneg _) (Complex.normSq_nonneg _))
  have norm : ∑ j, weight j = 1 := by simp only [Fintype.sum_prod_type, weight, ← Finset.mul_sum,
    pairMass, mix_row, mul_one, DensityMatrix.weights_sum, hn]
  have collapse (f : I → d × d → ℝ) : (∑ j, weight j * f j.1 j.2) =
      ∑ i, w i * ∑ r, pairMass (a i) (b i) r * f i r := by
    rw [Fintype.sum_prod_type]
    simp only [weight, mul_assoc, Finset.mul_sum]
  have defect_bound : ∑ j, weight j * defect (mismatch (a j.1) (b j.1) K j.2) ≤ Δ := by
    rw [collapse (fun i r => defect (mismatch (a i) (b i) K r))]
    exact le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (spectral_defect (a i) (b i) K (dom i).choose_spec) (hw i)) hd
  rw [← collapse]
  exact mean_match weight _ pos norm hm defect_bound hsmall

end Nonadditivity.SMBinWidth
