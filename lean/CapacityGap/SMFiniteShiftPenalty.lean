import CapacityGap.SMFiniteShiftGibbs

/-! The exponential cost of translating an effect, for arbitrary positive c. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem spectral_scalar (U : unitary (Mat d)) (f : d → ℝ) (r : ℝ) :
    spectral U (fun i => r*f i) = (r:ℂ) • spectral U f := by
  simp only [spectral,Complex.ofReal_mul,←map_smul]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [Matrix.diagonal,h]

private theorem spec_sub (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U (fun i => f i-g i) = spectral U f - spectral U g := by
  simp only [spectral,Complex.ofReal_sub,←map_sub]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [Matrix.diagonal,h]

private theorem spec_one_add (U : unitary (Mat d)) (f : d → ℝ) :
    spectral U (fun i => 1+f i) = 1+spectral U f := by
  have eq : Matrix.diagonal (fun i => ((1+f i : ℝ):ℂ)) =
      (1 : Mat d)+Matrix.diagonal (fun i => (f i : ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal,h]
  simp only [spectral,eq,map_add,map_one]

/-- Gibbs interpolation for the positive filter I+cL gives the finite
translated-test penalty, including when either state is singular. -/
theorem effect_shift_penalty {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) (L : Mat d) {K : ℝ}
    (dom : a.matrix ≤ K • b.matrix) (pos : 0 ≤ L) (con : L ≤ 1) (c : ℝ) (hc : 0<c) :
    Real.exp (-relativeEntropy a b-2*(1-(a.matrix*L).trace.re)*Real.log (1+c))-
      (1+2*c)/c^2 ≤ (L*CFC.sqrt b.matrix*L*CFC.sqrt b.matrix).trace.re := by
  let hL := (Matrix.nonneg_iff_posSemidef.mp pos).isHermitian
  let U := hL.eigenvectorUnitary
  let f := hL.eigenvalues
  have fL : spectral U f = L := hL.spectral_theorem.symm
  have fp (i : d) : 0 ≤ f i := (Matrix.nonneg_iff_posSemidef.mp pos).eigenvalues_nonneg i
  have f1 (i : d) : f i ≤ 1 := by
    have h : L ≤ algebraMap ℝ (Mat d) 1 := by simpa using con
    exact (le_algebraMap_iff_spectrum_le (R:=ℝ)).mp h _ (hL.eigenvalues_mem_spectrum_real i)
  let g (i : d) := 1+c*f i
  have gp (i : d) : 0<g i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (fp i))
  let X := root b
  let B := spectral U g
  have ma : B = 1+(c:ℂ) • L := by dsimp only [B,g]; rw [spec_one_add,spectral_scalar,fL]
  let v := (a.matrix*L).trace.re
  let u := (b.matrix*L).trace.re
  let t := (L*X*L*X).trace.re
  have up : 0 ≤ u := (Complex.nonneg_iff.mp
    (AdjointPurity.trace_mul_nonneg b.positive (Matrix.nonneg_iff_posSemidef.mp pos))).1
  have ub : u ≤ 1 := by simpa [u,b.normalized] using trace_mono _ b.positive con
  have tp : 0 ≤ t := by
    have h := (root_psd b).mul_mul_conjTranspose_same L
    rw [hL.eq] at h
    exact (Complex.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg h (root_psd b))).1
  have cyc : (X*L*X).trace = (b.matrix*L).trace := by
    rw [Matrix.trace_mul_comm (X*L),←Matrix.mul_assoc,root_sq]
  have cyc' : (L*X*X).trace = (b.matrix*L).trace := by
    rw [Matrix.mul_assoc,root_sq,Matrix.trace_mul_comm]
  have expan : (B*X*B*X).trace.re = 1 + 2*c*u + c^2*t := by
    rw [ma]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
    simp only [cyc,cyc',show X*X=b.matrix from root_sq b,b.normalized,Complex.add_re,
      Complex.re_ofReal_mul,Complex.one_re]
    dsimp only [u,t]; ring
  have bp : 0 < (B*X*B*X).trace.re := by
    rw [expan]; positivity
  let C := spectral U (fun i => Real.log (g i))
  have logop : ((Real.log (1+c):ℝ):ℂ) • L ≤ C := by
    apply Matrix.le_iff.mpr
    have h := spectral_psd U (fun i => Real.log (g i) - Real.log (1+c)*f i)
      (fun i => sub_nonneg.mpr (by simpa only [g,mul_comm (Real.log _) (f i)] using log_chord (fp i) (f1 i) hc))
    rw [spec_sub,spectral_scalar,fL] at h
    exact h
  have mono := trace_mono _ a.positive logop
  change _ ≤ (a.matrix*C).trace.re at mono
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at mono
  have store := tilted_trace a b dom U g gp bp
  change Real.exp (2*(a.matrix*C).trace.re-relativeEntropy a b) ≤ (B*X*B*X).trace.re at store
  rw [expan] at store
  let z := -relativeEntropy a b-2*(1-v)*Real.log (1+c)
  have identity : Real.exp (2*Real.log (1+c)+z) = (1+c)^2*Real.exp z := by
    rw [Real.exp_add,show 2*Real.log (1+c)=Real.log (1+c)+Real.log (1+c) by ring,Real.exp_add,
      Real.exp_log (by linarith : 0<1+c),sq]
  have scaled : c^2*Real.exp z ≤ 1+2*c+c^2*t := by
    calc
      _ ≤ (1+c)^2*Real.exp z := mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      _ = Real.exp (2*Real.log (1+c)+z) := identity.symm
      _ ≤ Real.exp (2*(a.matrix*C).trace.re-relativeEntropy a b) := by
        apply Real.exp_le_exp.mpr
        dsimp only [z,v]; linarith only [mono,mul_comm (Real.log (1+c)) (a.matrix*L).trace.re]
      _ ≤ _ := by nlinarith only [store,mul_le_mul_of_nonneg_left ub hc.le]
  rw [←root_eq_cfc b]
  change Real.exp z-(1+2*c)/c^2 ≤ t
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hc)).mp
  rw [sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos hc).ne']
  nlinarith only [scaled]
end Nonadditivity.SMFiniteShift
