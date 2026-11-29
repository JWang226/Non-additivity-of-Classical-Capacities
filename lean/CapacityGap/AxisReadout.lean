import CapacityGap.AxisSpectrum
import CapacityGap.FourierRecord

/-! Normalized measurement identity for every fresh coordinate of the physical Fourier record. -/
noncomputable section
namespace Nonadditivity.AxisReadout
open QIT CoreTensor Entropy FourierRecord AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Nonempty M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt)
  (U : Submodule (ZMod p) V) (v : V)

omit [Fintype V] [DecidableEq V] in
private theorem fresh (hv : v∉U) (u w : U) (j : ZMod p) (h : -u.val+w.val+j • v=0) : u=w := by
  have hmem : j • v ∈ U := by
    have e : j • v = u.val-w.val := by abel_nf at *; grind
    rw [e]
    exact U.sub_mem u.property w.property
  have hj : j=0 := by by_contra hn; exact hv ((U.smul_mem_iff hn).mp hmem)
  simp only [hj,zero_smul,add_zero] at h
  exact Subtype.ext (neg_add_eq_zero.mp h)

include ha in
theorem normalized (h₂ : (2:ZMod p)≠0) (hv : v∉U) (b : DensityMatrix (M×R))
    (C : U → CMatrix M) (E : ZMod p → CMatrix M)
    (heq : (∑ u,C u ⊗ₖ X.W u.val) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b)
    (hE : ∀ x,(E x).IsHermitian) (P : CMatrix (M×R)) (hP : P = ∑ x,E x ⊗ₖ projection B X v x)
    (H : ℝ) (hH : 0<H) :
    H*(∑ w, mass (Flagged.bellAmplitude (C w)) * ((ket (Flagged.bellAmplitude (C w))).matrix *
      (H⁻¹ • ShiftTests.shiftTest E (B v w.val))).trace.re) =
      p*(P*CFC.sqrt b.matrix*P*CFC.sqrt b.matrix).trace.re := by
  let W (u : V) : unitary (CMatrix R) := ⟨X.W u,WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero u⟩
  have h := ShiftTests.shift_readout W (fun u w => ZMod.stdAddChar (B u w/2)) X.mul (fun u => (X.adjoint u).symm)
    (fun u hu => by change (X.W u).trace=0; simp [X.trace,hu]) Subtype.val (fun j : ZMod p => j • v)
    (fresh U v hv) (projection B X v) coeff (fun _ => rfl) (fun u : U => B v u.val)
    ((p:ℂ)⁻¹*Fintype.card R) (fun w x => shift B X ha v h₂ w.val x) (mul_projection B X ha v)
    (trace_projection B X v (fun h => hv (h ▸ U.zero_mem))) C E hE
  dsimp only [W] at h
  rw [←hP,heq] at h
  simp only [Matrix.conjTranspose_smul,(Affinity.root_psd b).isHermitian.eq,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  have ht : (Affinity.root b*P*Affinity.root b*P).trace=(P*Affinity.root b*P*Affinity.root b).trace := by
    rw [Matrix.trace_mul_comm (Affinity.root b*P*Affinity.root b) P]
    simp only [Matrix.mul_assoc]
  rw [ht] at h
  have rankRe : (p:ℂ)⁻¹*Fintype.card R = (((p:ℝ)⁻¹*Fintype.card R:ℝ):ℂ) := by push_cast; rfl
  rw [rankRe] at h
  have hr := congrArg Complex.re h
  rw [normalized_shift_test C E _ H hH,←Affinity.root_eq_cfc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp [hp] at hr
  exact hr.symm.trans (mul_comm _ _)

end Nonadditivity.AxisReadout
