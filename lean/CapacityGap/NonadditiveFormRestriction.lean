import CapacityGap.ChartCore

/-! Principal coordinate restrictions in the upper-entry model for random forms. -/

namespace Nonadditivity.NonadditiveForm

open RandomForm

variable {m M : ℕ} {K : Type*} [Field K]

/-- Include the independent upper entries of a principal coordinate block. -/
def edges (e : Fin m ↪o Fin M) : UpperPairs (Fin m) ↪ UpperPairs (Fin M) where
  toFun ij := ⟨(e ij.val.1, e ij.val.2), e.strictMono ij.property⟩
  inj' := by
    intro a b eq
    apply Subtype.ext
    exact Prod.ext (e.injective (congrArg (fun z : UpperPairs (Fin M) => z.val.1) eq))
      (e.injective (congrArg (fun z : UpperPairs (Fin M) => z.val.2) eq))

/-- The independent upper entries of the principal subform on \(e\). -/
def restrict (e : Fin m ↪o Fin M) (J : UpperPairs (Fin M) → K) :
    UpperPairs (Fin m) → K := J ∘ edges e

@[simp] theorem matrix_restrict (e : Fin m ↪o Fin M) (J : UpperPairs (Fin M) → K) :
    ChartCore.matrix (restrict e J) = (ChartCore.matrix J).submatrix e e := by
  ext i j : 1
  rcases lt_trichotomy i j with lt | eq | gt
  · simp [ChartCore.matrix, restrict, edges, Matrix.submatrix_apply, lt]
  · simp [ChartCore.matrix, eq, Matrix.submatrix_apply]
  · simp [ChartCore.matrix, restrict, edges, Matrix.submatrix_apply, gt, gt.not_gt]

end Nonadditivity.NonadditiveForm
