import CapacityGap.MaskWords

/-! The residual-register labels coincide with the classical Schur words and fresh queries. -/
noncomputable section
namespace Nonadditivity.ResidualWords
open Finset RandomForm SchurProjection ChartWords
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I S A Q : Type*} [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
variable (J : UpperPairs I → ZMod p) (core : S ↪ I) (col : A ↪ I)
  (disjoint : ∀ s a, core s≠col a) (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det)

def words : (A → ZMod p) ≃ₗ[ZMod p] MaskWords.support J core col := by
  let f : (A → ZMod p) →ₗ[ZMod p] MaskWords.support J core col :=
    { toFun := fun x => ⟨⟨encode J core col x,residual_support J core col hi ⟨x,rfl⟩⟩,⟨x,rfl⟩⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add _ x y))
      map_smul' := fun a x => Subtype.ext (Subtype.ext (map_smul _ a x)) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    exact injective J core col disjoint (congrArg (fun z => z.val.val) h)
  · intro z
    obtain ⟨x,hx⟩ := z.property
    exact ⟨x,Subtype.ext (Subtype.ext hx)⟩

/-- The tested conjugation is the query's displacement in the residual factor. -/
def query (i : I) : (ChartCore.matrix J).toBilin'.orthogonal (coreSpan core) :=
  ⟨projected J core i,projected_mem J core hi i⟩

theorem test (row : Q ↪ I) (i : Q) (x : A → ZMod p) :
    ((ChartCore.matrix J).toBilin'.restrict ((ChartCore.matrix J).toBilin'.orthogonal (coreSpan core)))
      (query J core hi (row i)) (words J core col disjoint hi x).val =
      (SchurRectangle.schur row col core J).toLin' x i := ChartWords.test J core row col hi i x

omit [DecidableEq A] in
theorem fresh (i : I) (hcore : ∀ s, i≠core s) (hcol : ∀ a, i≠col a) :
    query J core hi i ∉ MaskWords.support J core col := by
  intro hz
  obtain ⟨x,hx⟩ := hz
  have h := congrFun hx i
  change (∑ j, x j • projected J core (col j)) i = projected J core i i at h
  have zero (j : A) : projected J core (col j) i=0 := by
    simp [projected,Finset.sum_apply,hcore,hcol]
  have one : projected J core i i=1 := by simp [projected,Finset.sum_apply,hcore]
  simp [Finset.sum_apply,zero,one] at h

end Nonadditivity.ResidualWords
