import CapacityGap.SchurRectangle

/-! Schur complements and principal minors of one fixed alternating form. -/

noncomputable section
namespace Nonadditivity.NonadditiveList

open Finset SchurRectangle RandomForm
open scoped Classical Matrix

variable {p m : ℕ} [Fact p.Prime]

private abbrev coordinates (T : Finset (Fin m)) : Fin T.card ↪ Fin m :=
  (T.orderEmbOfFin rfl).toEmbedding

/-- The residual query matrix for disjoint sets of queried, added and core coordinates. -/
def residual (J : UpperPairs (Fin m) → ZMod p) (Q A T : Finset (Fin m)) :
    Matrix (Fin Q.card) (Fin A.card) (ZMod p) :=
  schur (coordinates Q) (coordinates A) (coordinates T) J

/-- The determinant of the principal minor selected by a core. -/
def coreDet (J : UpperPairs (Fin m) → ZMod p) (T : Finset (Fin m)) : ZMod p :=
  ((ChartCore.matrix J).submatrix (coordinates T) (coordinates T)).det

end Nonadditivity.NonadditiveList
