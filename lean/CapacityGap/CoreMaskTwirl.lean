import CapacityGap.DualMask
import CapacityGap.ResidualTwirl

/-! The physical conditional mask channel in completed-core tensor coordinates. -/
noncomputable section
namespace Nonadditivity.CoreMaskTwirl
open Finset CoreTensor Submodule
open scoped Classical Matrix Kronecker

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable (B : LinearMap.BilinForm (ZMod p) V) (S : Submodule (ZMod p) V)
    (U : Submodule (ZMod p) (B.orthogonal S))

/-- The residual labels and the complete core together form the retained subspace. -/
def total : Submodule (ZMod p) V := S ⊔ U.map (B.orthogonal S).subtype

/-- On a residual test label the ambient and residual annihilators coincide. -/
def annihilator : B.orthogonal (total B S U) ≃ₗ[ZMod p] (B.restrict (B.orthogonal S)).orthogonal U where
  toFun z :=
    ⟨⟨z.val,fun s hs => z.property s (le_sup_left (b:=U.map (B.orthogonal S).subtype) hs)⟩,
      fun u hu => z.property u.val (le_sup_right (a:=S) (Submodule.mem_map.mpr ⟨u,hu,rfl⟩))⟩
  invFun z :=
    ⟨z.val.val,by
      intro w hw
      obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp ht
      change B (s+u.val) z.val.val=0
      rw [B.add_left,z.val.property _ hs,show B u.val z.val.val=0 from z.property u hu,zero_add]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype V] [DecidableEq V] {d r s : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]

omit [Fintype V] in
theorem residual_weyl (ha : B.IsAlt) (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
    (C : Representation (B.restrict (B.orthogonal S)) s) (z : B.orthogonal (total B S U)) :
    (tensor B ha S hc A C).W z.val = (1:Matrix r r ℂ) ⊗ₖ C.W (annihilator B S U z).val := by
  let e := S.prodEquivOfIsCompl (B.orthogonal S) hc
  have he : e.symm z.val=(0,(annihilator B S U z).val) := by
    apply e.symm_apply_eq.mpr
    change z.val=0+z.val
    simp
  change A.W (e.symm z.val).1 ⊗ₖ C.W (e.symm z.val).2=_
  rw [he,A.zero]

theorem twirl_in_chart (ha : B.IsAlt) (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
    (C : Representation (B.restrict (B.orthogonal S)) s) (X : Representation B d)
    (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ)
    (hg : ∀ v, g (X.W v) = (tensor B ha S hc A C).W v) (b : Matrix d d ℂ) :
    g ((Fintype.card (B.orthogonal (total B S U)):ℂ)⁻¹ • ∑ z : B.orthogonal (total B S U),
        X.W z.val * b * (X.W z.val)ᴴ) = ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b) := by
  let e := annihilator B S U
  have hg' (z : B.orthogonal (total B S U)) :
      g (X.W z.val)=(1:Matrix r r ℂ) ⊗ₖ C.W (e z).val :=
    (hg z.val).trans (residual_weyl B S U ha hc A C z)
  rw [map_smul,map_sum,Fintype.card_congr e.toEquiv]
  unfold ResidualTwirl.twirl
  congr 1
  have adj (a : Matrix d d ℂ) : g aᴴ = (g a)ᴴ := map_star g a
  simp only [map_mul,adj,hg']
  exact e.toEquiv.sum_comp (fun u => ((1:Matrix r r ℂ) ⊗ₖ C.W u.val) * g b * ((1:Matrix r r ℂ) ⊗ₖ C.W u.val)ᴴ)

/-- One physical change of coordinates serves every retained mask over the same completed core. -/
theorem physical_chart {m : ℕ} [Nonempty d] (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0) (S : Submodule (ZMod p) (Fin m → ZMod p))
    (hcore : CoreCompletion.radical B S=⊥) (X : Representation B d)
    (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d) :
    ∃ (r : Submodule (ZMod p) S) (s : Submodule (ZMod p) (B.orthogonal S))
      (hc : IsCompl S (B.orthogonal S)) (A : Representation (B.restrict S) r)
      (C : Representation (B.restrict (B.orthogonal S)) s)
      (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ),
      Fintype.card S=Fintype.card r*Fintype.card r ∧
      Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s ∧
      (∀ v, g (X.W v) = (tensor B ha S hc A C).W v) ∧
      (∀ (mask : Fin m → Bool) (U : Submodule (ZMod p) (B.orthogonal S)),
        DualMask.retained mask=total B S U → ∀ b : Matrix d d ℂ,
        g ((MaskAction.conditionalChannel mask (DualMask.displacement B ha hn X)).map b) =
          ResidualTwirl.twirl (B.restrict (B.orthogonal S)) C U (g b)) := by
  obtain ⟨hc,hS,hR⟩ := residual_nondegenerate B ha hn S hcore
  obtain ⟨r,hr,W,hz,hm,had,ht⟩ := PhysicalWeyl.exists_representation (B.restrict S) (fun x => ha x.val) hS h₂
  obtain ⟨s,hs,Z,hz',hm',had',ht'⟩ := PhysicalWeyl.exists_representation (B.restrict _) (fun x => ha x.val) hR h₂
  let A : Representation (B.restrict S) r := ⟨W,hz,hm,had,ht⟩
  let C : Representation (B.restrict (B.orthogonal S)) s := ⟨Z,hz',hm',had',ht'⟩
  have cr : Fintype.card S=Fintype.card r*Fintype.card r := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p) (V:=S),Module.card_eq_pow_finrank (K:=ZMod p) (V:=r),←pow_add,hr]
  have cs : Fintype.card (B.orthogonal S)=Fintype.card s*Fintype.card s := by
    rw [Module.card_eq_pow_finrank (K:=ZMod p) (V:=B.orthogonal S),Module.card_eq_pow_finrank (K:=ZMod p) (V:=s),←pow_add,hs]
  have hsize : Fintype.card (Fin m → ZMod p)=Fintype.card (r×s)*Fintype.card (r×s) := by
    rw [←Fintype.card_congr (S.prodEquivOfIsCompl (B.orthogonal S) hc).toEquiv,Fintype.card_prod,cr,cs,Fintype.card_prod]
    ring
  let Y := tensor B ha S hc A C
  obtain ⟨g,hg⟩ := WeylEquivalence.equivalent B ha X.W Y.W X.zero Y.zero X.mul Y.mul X.adjoint Y.adjoint
    X.trace Y.trace hd hsize
  refine ⟨r,s,hc,A,C,g,cr,cs,hg,?_⟩
  intro mask U hU b
  rw [DualMask.conditional_eq,hU]
  exact twirl_in_chart B S U ha hc A C X g hg b

end Nonadditivity.CoreMaskTwirl
