import CapacityGap.PhysicalWeyl
import CapacityGap.CoreCompletion
import CapacityGap.WeylEquivalence
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Tensor factors on a completed core, for the same physical Weyl representation. -/
noncomputable section
namespace Nonadditivity.CoreTensor
open Finset Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [DecidableEq V]

/-- A matrix realization of a Weyl law on a specified register. -/
structure Representation (B : LinearMap.BilinForm (ZMod p) V) (d : Type*) [Fintype d] [DecidableEq d] where
  W : V → Matrix d d ℂ
  zero : W 0=1
  mul : ∀ v w, W v * W w = ZMod.stdAddChar (B v w/2) • W (v+w)
  adjoint : ∀ v, W (-v)=(W v)ᴴ
  trace : ∀ v, (W v).trace=if v=0 then (Fintype.card d:ℂ) else 0

omit [DecidableEq V] in
/-- The ambient vector-space radical condition at a completed core implies
nondegeneracy on the core and on its orthogonal complement. -/
theorem residual_nondegenerate [FiniteDimensional (ZMod p) V] (B : LinearMap.BilinForm (ZMod p) V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (S : Submodule (ZMod p) V)
    (hcore : CoreCompletion.radical B S=⊥) :
    IsCompl S (B.orthogonal S) ∧ (B.restrict S).Nondegenerate ∧ (B.restrict (B.orthogonal S)).Nondegenerate := by
  have coreAlt : (B.restrict S).IsAlt := fun x => ha x.val
  have ns : (B.restrict S).Nondegenerate := coreAlt.isRefl.nondegenerate_iff_separatingLeft.mpr (by
    intro x hx
    apply Subtype.ext
    have hmem : x.val ∈ CoreCompletion.radical B S := ⟨x.property,fun y hy => hx ⟨y,hy⟩⟩
    rwa [hcore] at hmem)
  have hcomp := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl ns
  refine ⟨hcomp,ns,?_⟩
  have hAlt : (B.restrict (B.orthogonal S)).IsAlt := fun x => ha x.val
  apply hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply Subtype.ext
  apply hn.1
  intro y
  obtain ⟨s,hs,t,ht,rfl⟩ : ∃ s ∈ S, ∃ t ∈ B.orthogonal S, s+t=y := by
    rw [←Submodule.mem_sup,hcomp.sup_eq_top]
    exact Submodule.mem_top
  have hxs := ha.isRefl s x.val (x.property s hs)
  have hxt : B x.val t=0 := hx ⟨t,ht⟩
  simp [hxs,hxt]

variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
/-- Tensor products of the two Weyl systems give a representation with the
correct phase on the full displacement space. -/
def tensor (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt) (S : Submodule (ZMod p) V)
    (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) d)
    (C : Representation (B.restrict (B.orthogonal S)) e) : Representation B (d × e) := by
  let f := (S.prodEquivOfIsCompl (B.orthogonal S) hc).symm
  have split (v : V) : (f v).1.val + (f v).2.val = v := (S.prodEquivOfIsCompl (B.orthogonal S) hc).apply_symm_apply v
  have cross (s : S) (t : B.orthogonal S) : B s.val t.val=0 := t.property s.val s.property
  have phase (v w : V) : B v w = B (f v).1.val (f w).1.val + B (f v).2.val (f w).2.val := by
    calc
      _ = B ((f v).1.val+(f v).2.val) ((f w).1.val+(f w).2.val) := by rw [split,split]
      _ = _ := by simp [map_add,cross,ha.isRefl _ _ (cross (f w).1 (f v).2)]
  refine ⟨fun v => A.W (f v).1 ⊗ₖ C.W (f v).2,?_,?_,?_,?_⟩
  · simp [A.zero,C.zero]
  · intro v w
    rw [phase v w]
    simp only [←Matrix.mul_kronecker_mul,A.mul,C.mul,map_add,Prod.fst_add,Prod.snd_add,
      Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,add_div,AddChar.map_add_eq_mul]
    rw [mul_comm (ZMod.stdAddChar _) (ZMod.stdAddChar _)]
    rfl
  · intro v
    simp [A.adjoint,C.adjoint,Matrix.conjTranspose_kronecker]
  · intro v
    simp only [Matrix.trace_kronecker,A.trace,C.trace,Fintype.card_prod,Nat.cast_mul]
    by_cases h : v=0
    · simp [h]
    · have hne : f v ≠ 0 := (map_ne_zero_iff _ f.injective).mpr h
      have hh : (f v).1≠0 ∨ (f v).2≠0 := by
        by_contra! hh
        exact hne (Prod.ext hh.1 hh.2)
      rcases hh with hh|hh <;> simp [h,hh]

/-- Each completed mask admits a representation in tensor coordinates whose
commuting Weyl factors act on the core and its residual register. -/
theorem exists_tensor [Fintype V] [FiniteDimensional (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (S : Submodule (ZMod p) V) (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (d : Submodule (ZMod p) S) (e : Submodule (ZMod p) (B.orthogonal S))
      (_ : IsCompl S (B.orthogonal S)) (_ : Representation (B.restrict S) d)
      (_ : Representation (B.restrict (B.orthogonal S)) e),
      Fintype.card V=Fintype.card (d×e)*Fintype.card (d×e) := by
  obtain ⟨hc,hS,hT⟩ := residual_nondegenerate B ha hn S hcore
  obtain ⟨d,hd,W,hz,hm,hA,ht⟩ := PhysicalWeyl.exists_representation (B.restrict S) (fun x => ha x.val) hS h₂
  obtain ⟨e,he,Y,hz',hm',hA',ht'⟩ := PhysicalWeyl.exists_representation (B.restrict _) (fun x => ha x.val) hT h₂
  refine ⟨d,e,hc,⟨W,hz,hm,hA,ht⟩,⟨Y,hz',hm',hA',ht'⟩,?_⟩
  have dim := Submodule.finrank_add_eq_of_isCompl hc
  rw [Fintype.card_prod, Module.card_eq_pow_finrank (K:=ZMod p) (V:=V),
    Module.card_eq_pow_finrank (K:=ZMod p) (V:=d), Module.card_eq_pow_finrank (K:=ZMod p) (V:=e)]
  simp only [←pow_add]
  congr 1
  omega

/-- The original physical realization factorizes at every completed core
after one Hilbert-space isometry depending on that core. -/
theorem decomposes [Fintype V] [FiniteDimensional (ZMod p) V] [Nonempty d]
    (B : LinearMap.BilinForm (ZMod p) V) (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (X : Representation B d) (hd : Fintype.card V=Fintype.card d*Fintype.card d)
    (S : Submodule (ZMod p) V) (hcore : CoreCompletion.radical B S=⊥) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (U : EuclideanSpace ℂ d ≃ₗᵢ[ℂ] EuclideanSpace ℂ (r×s)),
      ∀ v, U.conjStarAlgEquiv (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=d) (X.W v)) =
        Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=r×s) ((tensor B ha S hc A C).W v) := by
  obtain ⟨r,s,hc,A,C,hsize⟩ := exists_tensor B ha hn h₂ S hcore
  let Y := tensor B ha S hc A C
  obtain ⟨g,hg⟩ := WeylEquivalence.equivalent B ha X.W Y.W X.zero Y.zero X.mul Y.mul
    X.adjoint Y.adjoint X.trace Y.trace hd hsize
  obtain ⟨U,hU⟩ := WeylEquivalence.spatial g
  refine ⟨r,s,hc,A,C,U,fun v => ?_⟩
  rw [←hU]
  exact congrArg (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=r×s)) (hg v)

end Nonadditivity.CoreTensor
