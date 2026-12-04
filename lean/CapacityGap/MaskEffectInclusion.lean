import CapacityGap.MaskIntersection
import CapacityGap.PhysicalSprinkling

/-! A test invariant under a mask twirl is invariant under every larger mask. -/
namespace Nonadditivity.SMFiniteShift
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A physical mask test stays invariant when further coordinates are retained. -/
theorem fixed_on_larger {p M : ℕ} [NeZero p] [Nonempty d]
    (S : PhysicalSprinkling.System p M d) (T U : Fin M → Bool)
    (extendsMask : ∀ i, T i = true → U i = true) (L : Matrix d d ℂ)
    (fixed : (MaskAction.conditionalChannel T S.U).map L = L) :
    (MaskAction.conditionalChannel U S.U).map L = L := by
  apply MaskIntersection.eq_of_coefficients S.W S.card S.orth
  intro v
  rw [MaskAction.conditional_coefficient S.U S.W S.conj]
  split_ifs with kept
  · rfl
  · have absent : ¬ ∀ i, v i ≠ 0 → T i = true :=
      fun ht => kept fun i hi => extendsMask i (ht i hi)
    simpa only [fixed, if_neg absent] using
      (MaskAction.conditional_coefficient S.U S.W S.conj T L v).symm

end Nonadditivity.SMFiniteShift
