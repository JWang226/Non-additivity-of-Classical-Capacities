import CapacityGap.AxisSpectrum
import CapacityGap.ChartRecord
import CapacityGap.FineWindow

/-! The physical matched-window effect on a single residual coordinate is a
family of positive binary memory effects with a common operator packing bound. -/
noncomputable section
namespace Nonadditivity.AxisBlocks
open QIT Channels Entropy CoreTensor AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)

omit [Fintype V] [FiniteDimensional (ZMod p) V] [Nonempty R] in
theorem binned_mem (U : Submodule (ZMod p) V) {I : Type*} [Fintype I] [DecidableEq I]
    (a b : DensityMatrix (M×R)) (τ υ : ℝ → Option I)
    (ha : a.matrix ∈ ChartFourier.algebra B X U) (hb : b.matrix ∈ ChartFourier.algebra B X U) :
    Affinity.binnedEffect a b τ υ ∈ ChartFourier.algebra B X U := by
  let S := ChartFourier.algebra (M:=M) B X U
  letI : IsClosed (S : Set (CMatrix (M×R))) := S.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  have hw (d : DensityMatrix (M×R)) (t : ℝ → Option I) (l : I) (hd : d.matrix ∈ S) :
      Affinity.window d t l ∈ S := by
    rw [show Affinity.window d t l = cfc (fun z : ℝ => if t z=some l then (1:ℝ) else 0) d.matrix by
      rw [d.positive.isHermitian.cfc_eq]; rfl]
    exact cfc_mem (𝕜':=ℂ) _ hd
  apply S.sum_mem
  exact fun l _ => S.mul_mem (S.mul_mem (hw b υ l hb) (hw a τ l ha)) (hw b υ l hb)

omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem sum_kron {I : Type*} [Fintype I] (C : I → CMatrix M) (D : CMatrix R) :
    (∑ i,C i) ⊗ₖ D = ∑ i,C i ⊗ₖ D := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [Matrix.sum_apply,Finset.sum_mul]

omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem kron_sum {I : Type*} [Fintype I] (C : CMatrix M) (D : I → CMatrix R) :
    C ⊗ₖ (∑ i,D i) = ∑ i,C ⊗ₖ D i := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [Matrix.sum_apply,Finset.mul_sum]

omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem sub_kron (A C : CMatrix M) (D : CMatrix R) :
    (A-C) ⊗ₖ D=A ⊗ₖ D-C ⊗ₖ D := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [sub_mul]

omit [FiniteDimensional (ZMod p) V] [Nonempty R] in
include ha in
/-- Fourier inversion along the cyclic line converts each matrix in this
algebra to an actual block operator in the residual spectral projections. -/
theorem expand_blocks (hv : v ≠ 0) (P : CMatrix (M×R))
    (hP : P ∈ ChartFourier.algebra B X (Submodule.span (ZMod p) {v})) :
    ∃ E : ZMod p → CMatrix M, P = ∑ x,E x ⊗ₖ projection B X v x := by
  let U := Submodule.span (ZMod p) {v}
  obtain ⟨A,eA⟩ := ChartFourier.expansion_of_mem B X U hP
  let f := LinearEquiv.toSpanNonzeroSingleton (ZMod p) V v hv
  let C (j : ZMod p) := A (f j)
  let D := projection B X v
  let E (x : ZMod p) := ∑ j, ZMod.stdAddChar (x*j) • C j
  have he (j : ZMod p) : X.W (j • v)=∑ x,ZMod.stdAddChar (x*j) • D x := by
    calc
      _ = X.W (j • v)*(∑ x,D x) := by rw [sum_projection B X v,Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_sum,D,eigen B X ha v]
  refine ⟨E,?_⟩
  rw [eA,←f.toEquiv.sum_comp (fun u => A u ⊗ₖ X.W u.val)]
  change (∑ j,C j ⊗ₖ X.W (j • v))=∑ x,(∑ j,ZMod.stdAddChar (x*j) • C j) ⊗ₖ D x
  simp only [he,kron_sum,sum_kron,Matrix.kronecker_smul,Matrix.smul_kronecker]
  rw [Finset.sum_comm]

omit [DecidableEq R] [Nonempty R] in
private theorem nonneg_factor (C : CMatrix M) (D : CMatrix R) (t : ℝ)
    (ht : 0<t) (hD : D.trace=t) (h : 0 ≤ C ⊗ₖ D) : 0 ≤ C := by
  have hh := (QIT.partialTraceB_posSemidef (Matrix.nonneg_iff_posSemidef.mp h)).nonneg
  change 0 ≤ QIT.partialTraceB (C ⊗ₖ D) at hh
  rw [show QIT.partialTraceB (C ⊗ₖ D)=D.trace • C from QIT.partialTraceB_kronecker C D,hD] at hh
  have hl := smul_nonneg (α:=ℝ) (inv_nonneg.mpr ht.le) (show 0 ≤ t • C from hh)
  simpa [smul_smul,ht.ne'] using hl

omit [Fintype V] [FiniteDimensional (ZMod p) V] in
include ha in
private theorem positive_blocks (hv : v≠0) (E : ZMod p → CMatrix M)
    (h : 0 ≤ ∑ x,E x ⊗ₖ projection B X v x) (y : ZMod p) : 0 ≤ E y := by
  let D := projection B X v
  let A : CMatrix (M×R) := (1:CMatrix M) ⊗ₖ D y
  have hh := ((Matrix.nonneg_iff_posSemidef.mp h).mul_mul_conjTranspose_same A).nonneg
  have term (x : ZMod p) : A * (E x ⊗ₖ D x) * Aᴴ = if x=y then E x ⊗ₖ D x else 0 := by
    dsimp only [A,D]
    rw [Matrix.conjTranspose_kronecker,(hermitian B X v y).eq,←Matrix.mul_kronecker_mul,
      ←Matrix.mul_kronecker_mul,mul_projection B X ha v]
    by_cases he : x=y <;> simp [he,Ne.symm,mul_projection B X ha v]
  have hc : A*(∑ x,E x ⊗ₖ D x)*Aᴴ=E y ⊗ₖ D y := by
    simp only [Matrix.mul_sum,Matrix.sum_mul,term,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [hc] at hh
  apply nonneg_factor (E y) (D y) ((p:ℝ)⁻¹*Fintype.card R) (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)) (Nat.cast_pos.mpr Fintype.card_pos)) _ hh
  exact (trace_projection B X v hv y).trans (by push_cast; rfl)

omit [FiniteDimensional (ZMod p) V] in
include ha in
theorem effect_blocks (hv : v ≠ 0) (P : CMatrix (M×R))
    (hP : P ∈ ChartFourier.algebra B X (Submodule.span (ZMod p) {v})) (h0 : 0 ≤ P) (h1 : P ≤ 1) :
    ∃ E : ZMod p → CMatrix M, P=∑ x,E x ⊗ₖ projection B X v x ∧ ∀ x,0 ≤ E x ∧ E x ≤ 1 := by
  obtain ⟨E,hE⟩ := expand_blocks B X ha v hv P hP
  have other : 1-P=∑ x,(1-E x) ⊗ₖ projection B X v x := by
    simp only [sub_kron,Finset.sum_sub_distrib,← kron_sum,sum_projection,hE,Matrix.one_kronecker_one]
  refine ⟨E,hE,fun x => ⟨positive_blocks B X ha v hv E (hE ▸ h0) x,?_⟩⟩
  apply sub_nonneg.mp
  exact positive_blocks B X ha v hv _ (other ▸ sub_nonneg.mpr h1) x

include ha in
omit [FiniteDimensional (ZMod p) V] in
/-- The core Loewner bound implies exactly p times that packing coefficient
for the memory effects, uniformly for every state. -/
theorem packing (hv : v ≠ 0) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (P : CMatrix (M×R)) (E : ZMod p → CMatrix M) (k : ℝ)
    (hP : P=∑ x,E x ⊗ₖ projection B X v x)
    (hpack : (ChartRecord.full B X ha).map P ≤ k • 1) :
    (∑ x,E x) ≤ ((p:ℝ)*k) • 1 := by
  let n : ℂ := Fintype.card R
  let q : ℂ := p
  have hptr (Z : ZMod p → CMatrix (M×R)) : QIT.partialTraceB (∑ i,Z i)=∑ i,QIT.partialTraceB (Z i) := by
    ext j k : 1
    simp only [QIT.partialTraceB,Matrix.sum_apply]
    rw [Finset.sum_comm]
  have hk (x : ZMod p) : QIT.partialTraceB (E x ⊗ₖ projection B X v x)=
    (projection B X v x).trace • E x := QIT.partialTraceB_kronecker _ _
  have hfull : (ChartRecord.full B X ha).map P = ((p:ℝ)⁻¹ • ∑ x,E x) ⊗ₖ (1:CMatrix R) := by
    rw [ChartRecord.full_map B X ha hn h₂ hd,hP,hptr]
    simp only [hk,trace_projection B X v hv,← Finset.smul_sum,maximallyMixed,
      Matrix.kronecker_smul,Matrix.smul_kronecker,smul_smul,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
    have hc : n⁻¹*(q⁻¹*n)=q⁻¹ := by field_simp [n,Fintype.card_ne_zero]
    change (n⁻¹*(q⁻¹*n)) • _ = _
    rw [hc]
    change (p:ℂ)⁻¹ • _=_
    rw [←Complex.ofReal_natCast p,←Complex.ofReal_inv]
    rfl
  have hh : 0 ≤ (k • (1:CMatrix M) - (p:ℝ)⁻¹ • ∑ x,E x) ⊗ₖ (1:CMatrix R) := by
    rw [sub_kron,Matrix.smul_kronecker k,Matrix.one_kronecker_one,←hfull]
    exact sub_nonneg.mpr hpack
  have hm := sub_nonneg.mp (nonneg_factor _ _ (Fintype.card R:ℝ) (by positivity) (by simp) hh)
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa only [smul_smul,mul_inv_cancel₀ hp,one_smul] using
    smul_le_smul_of_nonneg_left hm (show 0≤(p:ℝ) by positivity)

end Nonadditivity.AxisBlocks
