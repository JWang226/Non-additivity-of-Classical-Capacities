import CapacityGap.CoreTensor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.Matrix.Order

/-! Fourier expansion and the conjugation characters in the physical residual chart. -/
noncomputable section
namespace Nonadditivity.ChartFourier
open Finset
open scoped Classical Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V M R : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]

variable (B : LinearMap.BilinForm (ZMod p) V) (X : CoreTensor.Representation B R)
    (U : Submodule (ZMod p) V)

def generators : Set (Matrix (M×R) (M×R) ℂ) :=
  {x | ∃ (u : U) (C : Matrix M M ℂ), x = C ⊗ₖ X.W u.val}

def algebra : StarSubalgebra ℂ (Matrix (M×R) (M×R) ℂ) :=
  StarAlgebra.adjoin ℂ (generators B X U)

omit [Fintype V] [Fintype M] [DecidableEq M] in
private theorem generator (C : Matrix M M ℂ) (u : U) :
    C ⊗ₖ X.W u.val ∈ Submodule.span ℂ (generators B X U) :=
  Submodule.subset_span ⟨u,C,rfl⟩

omit [Fintype M] [DecidableEq M] in
private theorem expand {x : Matrix (M×R) (M×R) ℂ} (hx : x ∈ Submodule.span ℂ (generators B X U)) :
    ∃ C : U → Matrix M M ℂ, x = ∑ u, C u ⊗ₖ X.W u.val := by
  classical
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨v,D,rfl⟩ := h
    refine ⟨fun u => if u=v then D else 0,?_⟩
    rw [sum_eq_single v]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add a b ha hb ia ib =>
    obtain ⟨C,rfl⟩ := ia
    obtain ⟨D,rfl⟩ := ib
    exact ⟨fun u => C u + D u, by simp [Matrix.add_kronecker,Finset.sum_add_distrib]⟩
  | smul r a ha ia =>
    obtain ⟨C,rfl⟩ := ia
    exact ⟨fun u => r • C u, by simp [Matrix.smul_kronecker,Finset.smul_sum]⟩

private theorem algebra_in_span {x : Matrix (M×R) (M×R) ℂ} (hx : x ∈ algebra B X U) :
    x ∈ Submodule.span ℂ (generators B X U) := by
  let S := Submodule.span ℂ (generators (M:=M) B X U)
  change x ∈ StarAlgebra.adjoin ℂ (generators B X U) at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap a =>
    have one := generator B X U (1 : Matrix M M ℂ) 0
    have hone : (1 : Matrix (M×R) (M×R) ℂ) ∈ S := by simpa [X.zero] using one
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem a hone
  | add a b ha hb ia ib => exact S.add_mem ia ib
  | mul a b ha hb ia ib =>
    obtain ⟨C,rfl⟩ := expand B X U ia
    obtain ⟨D,rfl⟩ := expand B X U ib
    rw [Finset.sum_mul]
    apply S.sum_mem
    intro v _
    rw [Finset.mul_sum]
    apply S.sum_mem
    intro w _
    rw [←Matrix.mul_kronecker_mul,X.mul,Matrix.kronecker_smul]
    exact S.smul_mem _ (generator B X U (C v*D w) (v+w))
  | star a ha ia =>
    obtain ⟨C,rfl⟩ := expand B X U ia
    change (∑ w, C w ⊗ₖ X.W w.val)ᴴ ∈ S
    rw [Matrix.conjTranspose_sum]
    apply S.sum_mem
    intro v _
    rw [Matrix.conjTranspose_kronecker,←X.adjoint]
    exact generator B X U (C v)ᴴ (-v)

/-- Every element in the retained algebra expands over the retained labels. -/
theorem expansion_of_mem {A : Matrix (M×R) (M×R) ℂ} (hA : A ∈ algebra B X U) :
    ∃ C : U → Matrix M M ℂ, A = ∑ u, C u ⊗ₖ X.W u.val :=
  expand B X U (algebra_in_span B X U hA)

/-- The square root of a positive density in the mask algebra has a
Fourier expansion supported on the actual residual displacement subspace. -/
theorem sqrt_expansion [Nonempty R] {b : Matrix (M×R) (M×R) ℂ}
    (hb : b.PosSemidef) (hU : b ∈ algebra B X U) :
    ∃ C : U → Matrix M M ℂ, CFC.sqrt b =
      ∑ u, ((Real.sqrt (Fintype.card R):ℂ)⁻¹) • (C u ⊗ₖ X.W u.val) := by
  let S := algebra (M:=M) B X U
  letI : IsClosed (S : Set (Matrix (M×R) (M×R) ℂ)) := S.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  have hroot : CFC.sqrt b ∈ S := by
    rw [CFC.sqrt_eq_real_sqrt b (Matrix.nonneg_iff_posSemidef.mpr hb)]
    exact cfcₙ_mem (𝕜':=ℂ) Real.sqrt hU
  obtain ⟨D,hD⟩ := expand B X U (algebra_in_span B X U hroot)
  let c : ℂ := Real.sqrt (Fintype.card R)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  refine ⟨fun u => c • D u,?_⟩
  rw [hD]
  apply sum_congr rfl
  intro u _
  change _ = c⁻¹ • ((c • D u) ⊗ₖ X.W u.val)
  rw [Matrix.smul_kronecker,inv_smul_smul₀ hc]

omit [Fintype V] in
/-- Conjugation by the physical residual Weyl acts on each displacement
coefficient by its symplectic character. -/
theorem conjugate (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0) (v w : V) :
    X.W v * X.W w * (X.W v)ᴴ = ZMod.stdAddChar (B v w) • X.W w := by
  rw [←X.adjoint,X.mul,smul_mul_assoc,X.mul,smul_smul,←AddChar.map_add_eq_mul]
  have hp : B v w / 2 + B (v+w) (-v) / 2 = B v w := by
    have hneg := (ha.neg_eq v w).symm
    simp [map_add,ha v,hneg]
    field_simp
    ring
  rw [hp]
  simp

omit [Fintype V] in
theorem component_character (ha : B.IsAlt) (h₂ : (2:ZMod p)≠0)
    (y w : V) (C : Matrix M M ℂ) :
    ((1:Matrix M M ℂ) ⊗ₖ X.W y) * (C ⊗ₖ X.W w) * ((1:Matrix M M ℂ) ⊗ₖ X.W y)ᴴ =
      ZMod.stdAddChar (B y w) • (C ⊗ₖ X.W w) := by
  rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,
    conjugate B X ha h₂,Matrix.kronecker_smul]
  simp

/-- Exact orthogonality for the full residual Weyl characters, even if the
restriction to the retained labels is degenerate. -/
theorem characters (hn : B.Nondegenerate) (w t : V) :
    ∑ v, ZMod.stdAddChar (B v w) * star (ZMod.stdAddChar (B v t)) =
      if w=t then (Fintype.card V:ℂ) else 0 := by
  let ψ := ZMod.stdAddChar.compAddMonoidHom (B.flip (w-t)).toAddMonoidHom
  have term (v : V) : ZMod.stdAddChar (B v w)*star (ZMod.stdAddChar (B v t)) = ψ v := by
    have hn' : star (ZMod.stdAddChar (B v t)) = ZMod.stdAddChar (-B v t) := by
      rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
      exact (Circle.coe_inv_eq_conj _).symm
    change _ = ZMod.stdAddChar (B v (w-t))
    rw [hn',←AddChar.map_add_eq_mul,map_sub,sub_eq_add_neg]
  simp_rw [term]
  by_cases h : w=t
  · subst t
    simp [ψ]
  · rw [if_neg h]
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    apply sub_eq_zero.mp
    apply hn.2
    intro v
    apply ZMod.injective_stdAddChar
    change ψ v = _
    simp [hz]

end Nonadditivity.ChartFourier
