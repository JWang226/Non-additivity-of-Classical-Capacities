import CapacityGap.SchurProjection

/-! The physical Fourier labels are exactly words in the list-recovery matrix domain. -/
noncomputable section
namespace Nonadditivity.ChartWords
open Finset RandomForm SchurProjection
open scoped Matrix Classical
variable {K I S A Q : Type*} [Field K] [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- Encode a word by the corresponding displacement along the projected
added coordinates. -/
def encode (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I) : (A → K) →ₗ[K] (I → K) where
  toFun x := ∑ j, x j • projected J core (col j)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,smul_smul]

omit [Fintype I] in
theorem coordinate (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (disjoint : ∀ s a, core s ≠ col a) (x : A → K) (a : A) :
    encode J core col x (col a) = x a := by
  have h (i : A) : projected J core (col i) (col a) = if a=i then 1 else 0 := by
    simp [projected,Finset.sum_apply,Pi.single_apply,col.injective.eq_iff,
      fun s => (disjoint s a).symm]
  change (∑ i, x i • projected J core (col i)) (col a) = x a
  simp [Finset.sum_apply,h,mul_ite]

omit [Fintype I] in
/-- Coordinates at the added sites recover the label even if their
restricted pairing is degenerate. -/
theorem injective (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (disjoint : ∀ s a, core s ≠ col a) : Function.Injective (encode J core col) := by
  intro x y h
  funext a
  rw [←coordinate J core col disjoint x a,←coordinate J core col disjoint y a,h]

/-- Every retained Fourier word is realized exactly once in the projected
residual subspace. -/
def labels (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I) (disjoint : ∀ s a, core s ≠ col a) :
    (A → K) ≃ₗ[K] LinearMap.range (encode J core col) :=
  LinearEquiv.ofInjective _ (injective J core col disjoint)

omit [DecidableEq A] in
theorem residual_support (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det) :
    LinearMap.range (encode J core col) ≤ (ChartCore.matrix J).toBilin'.orthogonal (coreSpan core) := by
  rintro _ ⟨x,rfl⟩
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (projected_mem J core hi (col j)))

/-- The scalar commutator tested by query i is exactly the i-th output of
the same Schur linear map on the list-recovery word x. -/
theorem test (J : UpperPairs I → K) (core : S ↪ I) (row : Q ↪ I) (col : A ↪ I)
    (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det) (i : Q) (x : A → K) :
    (ChartCore.matrix J).toBilin' (projected J core (row i)) (encode J core col x) =
      (SchurRectangle.schur row col core J).toLin' x i := by
  simp [encode, map_sum,residual_pairing J core hi row col,Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct,mul_comm]

end Nonadditivity.ChartWords
