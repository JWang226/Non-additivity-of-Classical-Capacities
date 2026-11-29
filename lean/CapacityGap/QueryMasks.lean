import CapacityGap.ResidualWords
import CapacityGap.BlockSchur

/-! Adding a fresh physical coordinate updates the geometric residual
support by its projected cyclic line, for the core and for every enlargement. -/
noncomputable section
namespace Nonadditivity.QueryMasks
open CoreCompletion ChartCore RandomForm SchurProjection
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S : Type*} [Fintype I] [LinearOrder I] [Fintype S] [DecidableEq S]

theorem update (b : I → Bool) (i : I) : DualMask.retained (p:=p) (Function.update b i true) =
    DualMask.retained b ⊔ Submodule.span (ZMod p) {Pi.single i (1:ZMod p)} := by
  have setEq : (Finset.univ.filter fun k => Function.update b i true k=true) =
      insert i (Finset.univ.filter fun k => b k=true) := by
    ext k
    by_cases h : k=i <;> simp [h]
  unfold DualMask.retained maskSpan
  rw [setEq]
  simp only [Finset.coe_insert,Set.image_insert_eq,Submodule.span_insert,Pi.basisFun_apply]
  rw [sup_comm]

theorem update_of_projection (B : LinearMap.BilinForm (ZMod p) (I → ZMod p))
    (S : Submodule (ZMod p) (I → ZMod p)) (b : I → Bool)
    (U : Submodule (ZMod p) (B.orthogonal S)) (hb : DualMask.retained b = CoreMaskTwirl.total B S U)
    (i : I) (v : B.orthogonal S) (h : Pi.single i (1:ZMod p)-v.val ∈ S) :
    DualMask.retained (Function.update b i true) = CoreMaskTwirl.total B S (U ⊔ Submodule.span (ZMod p) {v}) := by
  rw [update,hb]
  simp only [CoreMaskTwirl.total,Submodule.map_sup,Submodule.map_subtype_span_singleton,←sup_assoc]
  let L := S ⊔ U.map (B.orthogonal S).subtype
  let e : I → ZMod p := Pi.single i 1
  have hc : e-v.val ∈ L := le_sup_left (a:=S) (b:=U.map (B.orthogonal S).subtype) h
  change L ⊔ Submodule.span (ZMod p) {e}=L ⊔ Submodule.span (ZMod p) {v.val}
  apply le_antisymm
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have h₁ := le_sup_left (a:=L) (b:=Submodule.span (ZMod p) {v.val}) hc
    have h₂ := le_sup_right (a:=L) (b:=Submodule.span (ZMod p) {v.val}) (Submodule.mem_span_singleton_self _)
    simpa only [sub_add_cancel] using (L⊔Submodule.span (ZMod p) {v.val}).add_mem h₁ h₂
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have h₁ := le_sup_left (a:=L) (b:=Submodule.span (ZMod p) {e}) hc
    have h₂ := le_sup_right (a:=L) (b:=Submodule.span (ZMod p) {e}) (Submodule.mem_span_singleton_self _)
    simpa only [sub_sub_cancel] using (L⊔Submodule.span (ZMod p) {e}).sub_mem h₂ h₁

theorem total_update (J : UpperPairs I → ZMod p) (core : S ↪ I)
    (hi : IsUnit ((matrix J).submatrix core core).det) (b : I → Bool)
    (U : Submodule (ZMod p) ((matrix J).toBilin'.orthogonal (coreSpan core)))
    (hb : DualMask.retained b = CoreMaskTwirl.total (matrix J).toBilin' (coreSpan core) U) (i : I) :
    DualMask.retained (Function.update b i true) =
      CoreMaskTwirl.total (matrix J).toBilin' (coreSpan core)
        (U ⊔ Submodule.span (ZMod p) {ResidualWords.query J core hi i}) := by
  apply update_of_projection _ _ b U hb
  change _-(_-_) ∈ _
  rw [sub_sub_cancel]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

section Blocks
open BlockSchur BlockCoordinates BlockGeometry
variable {n m : ℕ} {S : Fin n → Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

theorem block_update (J : UpperPairs (Fin m) → ZMod p) (core : ∀ j,S j ↪ Fin m)
    (hi : ∀ j, IsUnit ((matrix J).submatrix (core j) (core j)).det)
    (b : Fin (n*m) → Bool) (U : Submodule (ZMod p) ((manyForm (n:=n) J).orthogonal (coreSpace core)))
    (hb : DualMask.retained b=CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core) U)
    (j : Fin n) (i : Fin m) : DualMask.retained (Function.update b (finProdFinEquiv (j,i)) true)=
      CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core)
        (U ⊔ Submodule.span (ZMod p) {query J core hi j i}) := by
  apply update_of_projection _ _ b U hb
  have h (a : Fin n) (l : Fin m) : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) a l =
      if a=j then (Pi.single i 1 : Fin m → ZMod p) l else 0 := by
    change (Pi.single (finProdFinEquiv (j,i)) 1 : Fin (n*m) → ZMod p) (finProdFinEquiv (a,l))=_
    by_cases e : a=j <;> by_cases f : l=i <;> simp [Pi.single_apply,e,f,Prod.ext_iff]
  apply (mem_lift _ _).mpr
  intro a
  by_cases e : a=j
  · subst a
    have he : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) j=Pi.single i 1 := by funext l; simp [h]
    change blocks n m (_-single j (projected J (core j) i)) j ∈ _
    rw [map_sub,Pi.sub_apply,he]
    simp only [single,LinearEquiv.apply_symm_apply,Pi.single_eq_same,projected,sub_sub_cancel]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)
  · have he : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) a=0 := by funext l; simp [h,e]
    change blocks n m (_-single j (projected J (core j) i)) a ∈ _
    rw [map_sub,Pi.sub_apply,he]
    simp [single,e]

end Blocks
end Nonadditivity.QueryMasks
