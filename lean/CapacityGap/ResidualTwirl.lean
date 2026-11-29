import CapacityGap.ChartFourier

/-! Full residual Weyl averaging projects a matrix onto the supported Fourier algebra. -/
noncomputable section
namespace Nonadditivity.ResidualTwirl
open Finset CoreTensor ChartFourier
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R)
    (U : Submodule (ZMod p) V)

def twirl (b : Matrix (M×R) (M×R) ℂ) : Matrix (M×R) (M×R) ℂ :=
  (Fintype.card (B.orthogonal U):ℂ)⁻¹ • ∑ y : B.orthogonal U,
    ((1:Matrix M M ℂ) ⊗ₖ X.W y.val) * b * ((1:Matrix M M ℂ) ⊗ₖ X.W y.val)ᴴ

omit [FiniteDimensional (ZMod p) V] [Fintype M] [DecidableEq M] in
/-- Coefficients in the full residual Weyl basis can be extracted independently
for every memory pair of indices. -/
theorem expand_full (ha : B.IsAlt) (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (b : Matrix (M×R) (M×R) ℂ) :
    ∃ C : V → Matrix M M ℂ, b = ∑ w, C w ⊗ₖ X.W w := by
  classical
  let f := basisOfLinearIndependentOfCardEqFinrank (WeylBasis.independent B X.W ha X.mul X.adjoint X.trace)
    (by simpa [Module.finrank_matrix] using hd)
  have hf : (f : V → Matrix R R ℂ)=X.W := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let slice (i j : M) : Matrix R R ℂ := fun r s => b (i,r) (j,s)
  let C (w : V) : Matrix M M ℂ := fun i j => (f.repr (slice i j)) w
  refine ⟨C,Matrix.ext ?_⟩
  rintro ⟨i,r⟩ ⟨j,s⟩
  have h := congrFun (congrFun (f.sum_repr (slice i j)) r) s
  simpa only [hf,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply,C,slice] using h.symm

omit [DecidableEq V] in
private theorem sum_character (ha : B.IsAlt) (hn : B.Nondegenerate) (w : V) :
    ∑ y : B.orthogonal U, ZMod.stdAddChar (B y.val w) =
      if w∈U then (Fintype.card (B.orthogonal U):ℂ) else 0 := by
  by_cases h : w ∈ U
  · have zero (y : B.orthogonal U) : B y.val w=0 := ha.isRefl _ _ (y.property _ h)
    simp [zero,h]
  · rw [if_neg h]
    let ψ := ZMod.stdAddChar.compAddMonoidHom ((B.flip w).comp (B.orthogonal U).subtype).toAddMonoidHom
    change ∑ y, ψ y=0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    rw [←LinearMap.BilinForm.orthogonal_orthogonal hn ha.isRefl U]
    intro y hy
    change B y w=0
    apply ZMod.injective_stdAddChar
    change ψ ⟨y,hy⟩=_
    simp [hz]

omit [Nonempty R] in
/-- Averaging the conjugations removes exactly the displacement components
outside U. The statement applies to arbitrary memory operators. -/
theorem twirl_component (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (w : V) (C : Matrix M M ℂ) :
    twirl B X U (C ⊗ₖ X.W w) = if w∈U then C ⊗ₖ X.W w else 0 := by
  unfold twirl
  simp_rw [component_character B X ha h₂]
  rw [←Finset.sum_smul,sum_character B U ha hn w]
  split_ifs
  · exact inv_smul_smul₀ (show (Fintype.card (B.orthogonal U):ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero) _
  · simp

/-- The input to the supported square-root Fourier expansion is an actual
uniform Weyl twirl of an arbitrary full-register matrix. -/
theorem twirl_mem (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) (b : Matrix (M×R) (M×R) ℂ) :
    twirl B X U b ∈ algebra B X U := by
  obtain ⟨C,hC⟩ := expand_full B X ha hd b
  rw [hC]
  have lin : twirl B X U (∑ v, C v ⊗ₖ X.W v) = ∑ v, twirl B X U (C v ⊗ₖ X.W v) := by
    unfold twirl
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm,Finset.smul_sum]
  rw [lin]
  apply (algebra B X U).sum_mem
  intro w _
  rw [twirl_component B X U ha hn h₂]
  split_ifs with hw
  · exact StarAlgebra.subset_adjoin ℂ (generators B X U) ⟨⟨w,hw⟩,C w,rfl⟩
  · exact (algebra B X U).zero_mem

omit [FiniteDimensional (ZMod p) V] [Nonempty R] in
theorem twirl_positive {b : Matrix (M×R) (M×R) ℂ} (hb : b.PosSemidef) :
    (twirl B X U b).PosSemidef := by
  unfold twirl
  apply Matrix.nonneg_iff_posSemidef.mp
  apply smul_nonneg (by positivity)
  exact (Matrix.posSemidef_sum _ (fun y _ => hb.mul_mul_conjTranspose_same _)).nonneg

/-- The square root of the actual enlarged residual output has coefficients
only on its retained subspace. -/
theorem sqrt_twirl (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R) {b : Matrix (M×R) (M×R) ℂ} (hb : b.PosSemidef) :
    ∃ C : U → Matrix M M ℂ, CFC.sqrt (twirl B X U b) =
      ∑ u, ((Real.sqrt (Fintype.card R):ℂ)⁻¹) • (C u ⊗ₖ X.W u.val) :=
  sqrt_expansion B X U (twirl_positive B X U hb) (twirl_mem B X U ha hn h₂ hd b)

end Nonadditivity.ResidualTwirl
