import CapacityGap.SMFiniteTiltDefs
import CapacityGap.NonadditiveSingleWeight
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The finite stationary tilt in bits and the collision range on the original mask. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- Taylor's inequality at the moving tilt. The remainder is pη² even at η=1/2. -/
theorem stationary_taylor {p k l η g : ℝ} (hp : 0 < p) (hk : 0 ≤ k)
    (size : 1 + k + k^2/2 ≤ p) (hl : 1/2 ≤ l) (hl' : l ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hg : 0 ≤ g) (hg' : g ≤ p) :
    let μ := l+(1-l)*η
    let c := (k/p)*(l/μ)*(1-η)
    η*(k*g/p-1) - p*η^2 ≤ Real.log 2 * gain p η c g := by
  intro μ c
  have hlpos : 0 < l := by linarith
  have hμ : 0 < μ := add_pos_of_pos_of_nonneg hlpos (mul_nonneg (sub_nonneg.mpr hl') hη.le)
  have hcoin : 0 < 1-η := by linarith
  have first : -η - η^2 ≤ Real.log (1-η) := by
    simpa only [← sub_eq_add_neg, neg_sq] using Collision.log_quadratic (x := -η) (by linarith)
  let y := η*k*l/μ
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (mul_nonneg hη.le hk) hlpos.le) hμ.le
  have ratio : (1-η+η*p*c)/(1-η) = 1+y := by
    dsimp only [c,y]
    field_simp [hp.ne',hμ.ne',hcoin.ne']
  have up : y ≤ η*k := (div_le_iff₀ hμ).mpr (by
    have := le_add_of_nonneg_right (a:=l) (mul_nonneg (sub_nonneg.mpr hl') hη.le)
    exact mul_le_mul_of_nonneg_left this (mul_nonneg hη.le hk))
  have lower : η*k-k*η^2 ≤ y := by
    apply (le_div_iff₀ hμ).2
    have ht : 0 ≤ k*η^2 := mul_nonneg hk (sq_nonneg _)
    have hsmall := mul_nonneg (show 0 ≤ 2*l-1 by linarith) ht
    have hthird := mul_nonneg (sub_nonneg.mpr hl') (mul_nonneg ht hη.le)
    dsimp only [μ]
    nlinarith only [hsmall,hthird]
  have quadratic : y - y^2/2 ≤ Real.log (1+y) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg hy)
    rw [le_div_iff₀ (show 0 < y+2 by linarith)]
    nlinarith only [pow_nonneg hy 3]
  have sqBound := pow_le_pow_left₀ hy up 2
  have second : η*k - (k+k^2/2)*η^2 ≤ Real.log (1+y) := by
    nlinarith only [lower,quadratic,sqBound]
  have frac := div_nonneg hg hp.le
  have weighted := mul_le_mul_of_nonneg_left second frac
  have reduce := mul_le_of_le_one_left (mul_nonneg (show 0 ≤ k+k^2/2 by positivity) (sq_nonneg η))
    ((div_le_one hp).mpr hg' : g/p ≤ 1)
  have budget := mul_le_mul_of_nonneg_right size (sq_nonneg η)
  unfold gain Real.logb
  rw [ratio, show Real.log 2 * (Real.log (1-η)/Real.log 2 + (g/p)*(Real.log (1+y)/Real.log 2)) =
      Real.log (1-η) + (g/p)*Real.log (1+y) by field_simp]
  rw [show k*g/p = (g/p)*k by ring]
  linear_combination first + weighted + reduce + budget

/-- After the Bernoulli mask average the curvature remainder is multiplied by
the omitted-site mass 1-λ. The upper premise is the logarithmic purity budget,
before either the Taylor expansion or division by η. -/
theorem finite_tilt {ι : Type*} [Fintype ι] (w G : ι → ℝ)
    {p k l η δ : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (size : 1 + k + k^2/2 ≤ p)
    (hl : 1/2 ≤ l) (hl' : l ≤ 1) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1-l) (range : ∀ i, G i ∈ Set.Icc 0 p)
    (purity : ∑ i, w i * gain p η ((k/p)*(l/(l+(1-l)*η))*(1-η)) (G i) ≤ δ) :
    ∑ i, w i*(k*G i/p-1) ≤ (Real.log 2)*δ/η + (1-l)*p*η := by
  let c := (k/p)*(l/(l+(1-l)*η))*(1-η)
  have localBound (i : ι) : η*(k*G i/p-1)-p*η^2 ≤ Real.log 2 * gain p η c (G i) :=
    stationary_taylor hp hk size hl hl' hη hη' (range i).1 (range i).2
  have combined := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (localBound i) (hw i)
  simp only [mul_sub, mul_left_comm (w _) η, mul_left_comm (w _) (Real.log 2),
    sum_sub_distrib, ← mul_sum, ← sum_mul, mass] at combined
  have logBound := mul_le_mul_of_nonneg_left purity (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  change Real.log 2 * (∑ i, w i * gain p η c (G i)) ≤ _ at logBound
  rw [add_comm, ← sub_le_iff_le_add', le_div_iff₀ hη]
  simp only [mul_sub, mul_one, sum_sub_distrib, mass]
  nlinarith only [combined,logBound]

/-- The normalized square-root overlap of two density matrices is at most one. -/
private theorem root_overlap_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) : (root a * root b).trace.re ≤ 1 := by
  let X := root a - root b
  have herm : Xᴴ = X := by dsimp [X]; simp only [Matrix.conjTranspose_sub,
    (root_psd a).isHermitian.eq,(root_psd b).isHermitian.eq]
  have pos := (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1
  change 0 ≤ (Xᴴ * X).trace.re at pos
  rw [herm] at pos
  dsimp only [X] at pos
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    root_sq, a.normalized, b.normalized, Complex.one_re, Matrix.trace_mul_comm (root b) (root a)] at pos
  linarith only [pos]

/-- Nonnegativity of the order-two divergence for supported density matrices,
including singular references. The formal collision uses a pseudoinverse on support. -/
theorem one_le_collision {d : Type*} [Fintype d] [DecidableEq d] (a b : DensityMatrix d)
    {K : ℝ} (dom : a.matrix ≤ K • b.matrix) : 1 ≤ collision a b := by
  have jensen := jensen_affinity a b (kernel_orthogonality_of_le a b dom)
  have entropy := Real.exp_le_one_iff.mp (jensen.trans (root_overlap_le_one a b))
  have lower := (Real.one_le_exp (by linarith : 0 ≤ relativeEntropy a b / 2)).trans
    ((positive_half_jensen a b).trans (positive_half_collision a b dom))
  by_contra! contra
  rcases le_total (collision a b) 0 with z | positive
  · rw [Real.sqrt_eq_zero_of_nonpos z] at lower
    linarith only [lower]
  · nlinarith only [Real.sq_sqrt positive,lower,contra, sq_nonneg (Real.sqrt (collision a b)-1)]

private theorem inv_sandwich_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (b : DensityMatrix d) : invRoot b * b.matrix * invRoot b ≤ 1 := by
  let C := Unitary.conjStarAlgAut ℂ (Mat d) (basis b)
  let s (i : d) := (Real.sqrt (b.weights i))⁻¹
  have diag (i : d) : s i * b.weights i * s i ≤ 1 := by
    by_cases hz : b.weights i = 0
    · simp [s,hz]
    · have h := Real.sq_sqrt (b.weights_nonneg i)
      have hn := (Real.sqrt_pos.mpr (lt_of_le_of_ne (b.weights_nonneg i) (Ne.symm hz))).ne'
      dsimp [s]
      field_simp [hn]
      nlinarith only [h]
  have H := spectral_psd (basis b) (fun i => 1-s i*b.weights i*s i)
    (fun i => sub_nonneg.mpr (diag i))
  apply Matrix.le_iff.mpr
  convert H using 1
  conv_lhs => rw [← spectral_weights b]
  change 1-C (Matrix.diagonal (fun i => (s i : ℂ))) * C (Matrix.diagonal (fun i => (b.weights i : ℂ))) *
    C (Matrix.diagonal (fun i => (s i : ℂ))) = C (Matrix.diagonal _)
  rw [←map_mul, ←map_mul, ←map_one C, ←map_sub, Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  ext i j
  by_cases e : i=j <;> simp [e,Matrix.diagonal]

/-- Domination bounds the order-two collision even for a singular reference. -/
theorem collision_le_of_domination {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) {K : ℝ} (hK : 0 ≤ K) (dom : a.matrix ≤ K • b.matrix) :
    collision a b ≤ K := by
  let Z := invRoot b
  have herm : Zᴴ = Z := (spectral_psd (basis b) _ (fun i => inv_nonneg.mpr (Real.sqrt_nonneg _))).isHermitian.eq
  have squeezed := (Matrix.le_iff.mp dom).conjTranspose_mul_mul_same Z
  simp only [herm,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] at squeezed
  have strong : Z * (a.matrix * Z) ≤ K • (1 : Mat d) := (Matrix.le_iff.mpr squeezed).trans
    (smul_le_smul_of_nonneg_left (by simpa only [Matrix.mul_assoc] using inv_sandwich_le_one b) hK)
  have upper := trace_mono _ a.positive strong
  simp only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,
    a.normalized,mul_one,Complex.ofReal_re] at upper
  unfold collision
  dsimp only
  rw [show (root a*Z*root a)*(root a*Z*root a) =
      root a*((Z*(root a*root a)*Z)*root a) by noncomm_ring,
    Matrix.trace_mul_comm (root a),
    show (Z*(root a*root a)*Z)*root a*root a = (Z*(root a*root a)*Z)*(root a*root a) by noncomm_ring, root_sq,
    Matrix.trace_mul_comm (Z*a.matrix*Z), Matrix.mul_assoc]
  exact upper

/-- For an original mask and its one-site extension the concrete Born collision
belongs to [1,p]. The input can have any rank. -/
theorem mask_collision_range {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Mat d)) (ρ : DensityMatrix d) (T : Fin m → Bool)
    (i : Fin m) :
    let a := (MaskAction.conditionalChannel (Function.update T i true) U).output ρ
    let b := (MaskAction.conditionalChannel T U).output ρ
    collision a b ∈ Set.Icc 1 (p : ℝ) := by
  intro a b
  have dom := MaskAffinity.adjacent_domination U T i ρ
  exact ⟨one_le_collision a b dom, collision_le_of_domination a b (Nat.cast_nonneg p) dom⟩

end Nonadditivity.SMFiniteTilt
