import CapacityGap.FineWindow
import CapacityGap.SMBinWidth

/-! Squared matched-bin probability and the resulting physical test effect. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin
open Affinity Entropy Channels
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

private theorem spectral_mul (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i * g i) := by
  simp only [spectral, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

omit [Fintype L] in
private theorem disjoint_windows (a : DensityMatrix d) (τ : ℝ → Option L)
    {l j : L} (hl : l ≠ j) : window a τ l * window a τ j = 0 := by
  change spectral (basis a) (fun i => if τ (a.weights i) = some l then 1 else 0) *
    spectral (basis a) (fun i => if τ (a.weights i) = some j then 1 else 0) = 0
  rw [spectral_mul]
  have zero : (fun i => (if τ (a.weights i) = some l then (1:ℝ) else 0) *
      (if τ (a.weights i) = some j then 1 else 0)) = fun _ => 0 := by
    funext i
    split_ifs <;> simp_all
  rw [zero]
  simp [spectral]

private theorem trace_variance (a : DensityMatrix d) (X : Mat d) :
    (a.matrix*X).trace.re ^ 2 ≤ (a.matrix*(X*Xᴴ)).trace.re := by
  let v := (a.matrix*X).trace.re
  let Y := X - (v:ℂ) • (1 : Mat d)
  have nonneg := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg a.positive
    (Matrix.posSemidef_self_mul_conjTranspose Y))).1
  have starReal : (a.matrix*Xᴴ).trace.re = v := by
    have h := congrArg (fun B : Mat d => B.trace.re) (show (a.matrix*X)ᴴ=Xᴴ*a.matrix by
      rw [Matrix.conjTranspose_mul, a.positive.isHermitian.eq])
    simpa only [Function.comp_apply,Matrix.trace_conjTranspose, Complex.star_def,
      Complex.conj_re, Matrix.trace_mul_comm Xᴴ a.matrix, v] using h.symm
  have id : a.matrix*(Y*Yᴴ) = a.matrix*(X*Xᴴ) - (v:ℂ) • (a.matrix*Xᴴ) -
      (v:ℂ) • (a.matrix*X) + (v:ℂ) • ((v:ℂ) • a.matrix) := by
    simp only [Y, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_sub]
    abel
  change 0 ≤ (a.matrix*(Y*Yᴴ)).trace.re at nonneg
  rw [id, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, a.normalized] at nonneg
  simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_one,starReal] at nonneg
  dsimp only [v] at *
  linarith only [nonneg]

/-- The Born acceptance of the successive projector test is at least the
square of the probability that a spectral pair has matching labels. -/
theorem binned_acceptance_sq (a b : DensityMatrix d) (τ υ : ℝ → Option L) :
    (agreedMass a b τ υ)^2 ≤ (a.matrix*binnedEffect a b τ υ).trace.re := by
  let P := window a τ
  let Q := window b υ
  let X := ∑ l, Q l*P l
  have self (z : DensityMatrix d) (s : ℝ → Option L) (l : L) :
      (window z s l)ᴴ = window z s l :=
    (Matrix.nonneg_iff_posSemidef.mp (window_effect z s l).1).isHermitian.eq
  have bin (l : L) : (a.matrix*(Q l*P l)).trace.re =
      ∑ i, ∑ j, (a.weights i * (if τ (a.weights i) = some l then 1 else 0)) *
        (if υ (b.weights j) = some l then 1 else 0) * mix (basis a) (basis b) i j := by
    rw [←Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [←spectral_weights a]
    change (spectral (basis a) _ * spectral (basis a) _ * spectral (basis b) _).trace.re = _
    rw [spectral_mul, spectral_pair]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ((if τ (a.weights i) = some l then (1:ℝ) else 0) * a.weights i) * _ * _ = _
    rw [mul_comm _ (a.weights i)]
    rfl
  have traceX : (a.matrix*X).trace.re = agreedMass a b τ υ := by
    simp only [X, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, bin, agreedMass]
    rfl
  have square : X*Xᴴ = binnedEffect a b τ υ := by
    simp only [X, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, P, Q, self, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_sum, Finset.sum_eq_single l]
    · simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (window b υ l), (window_effect a τ l).2.2]
    · intro j _ hj
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (window b υ l), disjoint_windows a τ hj.symm]
      simp
    · simp
  rw [←traceX, ←square]
  exact trace_variance a X

end Nonadditivity.SMFiniteBin
