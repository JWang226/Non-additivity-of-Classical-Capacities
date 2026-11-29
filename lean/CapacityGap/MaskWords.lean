import CapacityGap.ChartWords
import CapacityGap.DualMask

/-! Retained coordinate masks are exactly a completed core plus the projected Schur words. -/
noncomputable section
namespace Nonadditivity.MaskWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
local notation "P" => coreSpan (K:=ZMod p) core

omit [Fintype I] in
private theorem basis_mem {T : Type*} [Fintype T] [DecidableEq T] (j : T ↪ I) (t : T) :
    Pi.single (j t) (1:ZMod p) ∈ coreSpan j := Submodule.subset_span ⟨t,rfl⟩

omit [Fintype I] in
private theorem correction (i : I) :
    (∑ s, coefficients J core s i • Pi.single (core s) 1) ∈ P :=
  Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (basis_mem core s))

omit [Fintype I] in
theorem split :
    P ⊔ LinearMap.range (encode J core col) = P ⊔ coreSpan col := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨x,rfl⟩
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.sub_mem _ (le_sup_right (a:=P) (b:=coreSpan col) (basis_mem col j)) (le_sup_left (a:=P) (b:=coreSpan col) (correction J core (col j)))
  · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    let c := ∑ s, coefficients J core s (col j) • Pi.single (core s) 1
    have hh : Pi.single (col j) (1:ZMod p)=c+projected J core (col j) := by
      unfold projected
      abel
    change Pi.single (col j) (1:ZMod p) ∈ P ⊔ LinearMap.range (encode J core col)
    rw [hh]
    apply Submodule.add_mem
    · exact le_sup_left (a:=P) (b:=LinearMap.range (encode J core col)) (correction J core (col j))
    · apply le_sup_right (a:=P) (b:=LinearMap.range (encode J core col))
      refine ⟨Pi.single j 1,?_⟩
      simp [encode,Pi.single_apply,ite_smul]

theorem retained_split (mask : I → Bool) (hm : ∀ i, mask i=true ↔ i∈Set.range core ∨ i∈Set.range col) :
    DualMask.retained (p:=p) mask=P ⊔ coreSpan col := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [Pi.basisFun_apply]
    rcases (hm i).mp (mem_filter.mp hi).2 with ⟨s,rfl⟩|⟨a,rfl⟩
    · exact le_sup_left (a:=P) (b:=coreSpan col) (basis_mem core s)
    · exact le_sup_right (a:=P) (b:=coreSpan col) (basis_mem col a)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      exact Submodule.subset_span ⟨core s,mem_filter.mpr ⟨mem_univ _,(hm _).mpr (.inl ⟨s,rfl⟩)⟩,Pi.basisFun_apply ..⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact Submodule.subset_span ⟨col a,mem_filter.mpr ⟨mem_univ _,(hm _).mpr (.inr ⟨a,rfl⟩)⟩,Pi.basisFun_apply ..⟩

/-- The Fourier support as a submodule of the residual displacement space. -/
def support : Submodule (ZMod p) ((ChartCore.matrix J).toBilin'.orthogonal P) :=
  (LinearMap.range (encode J core col)).comap ((ChartCore.matrix J).toBilin'.orthogonal P).subtype

omit [DecidableEq A] in
theorem support_map (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det) :
    (support J core col).map ((ChartCore.matrix J).toBilin'.orthogonal P).subtype = LinearMap.range (encode J core col) := by
  apply le_antisymm
  · rintro x ⟨u,hu,rfl⟩
    exact hu
  · intro x hx
    exact ⟨⟨x,residual_support J core col hi hx⟩,hx,rfl⟩

theorem retained (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det)
    (mask : I → Bool) (hm : ∀ i, mask i=true ↔ i∈Set.range core ∨ i∈Set.range col) :
    DualMask.retained (p:=p) mask = P ⊔ (support J core col).map ((ChartCore.matrix J).toBilin'.orthogonal P).subtype := by
  rw [support_map J core col hi,split J core col,retained_split core col mask hm]

end Nonadditivity.MaskWords
