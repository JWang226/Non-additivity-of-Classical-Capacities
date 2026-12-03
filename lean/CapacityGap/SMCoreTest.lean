import CapacityGap.MaskIntersection

/-! Transfer of the one-coordinate test in Lemma S9 to the completed mask. -/
namespace Nonadditivity.MaskIntersection
open Channels
open scoped Matrix

/-- Completing the mask leaves its action on a local test unchanged whenever
the tested coordinate remains outside the completed mask. -/
theorem completed_mask_test {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v w, ((W v)ᴴ * W w).trace = if v = w then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ j, y j * v j) • W v)
    (T C : Fin m → Bool) (extendsMask : ∀ j, T j = true → C j = true)
    (i : Fin m) (outside : C i = false) (L : Matrix d d ℂ)
    (localTest : (MaskAction.conditionalChannel (Function.update T i true) U).map L = L) :
    (MaskAction.conditionalChannel C U).map L = (MaskAction.conditionalChannel T U).map L := by
  classical
  apply eq_of_coefficients W hcard horth
  intro v
  simp only [MaskAction.conditional_coefficient U W hconj]
  by_cases kept : ∀ j, v j ≠ 0 → T j = true
  · rw [if_pos kept, if_pos (fun j hj => extendsMask j (kept j hj))]
  rw [if_neg kept]
  split_ifs with inCore
  · have absent : ¬ ∀ j, v j ≠ 0 → Function.update T i true j = true := by
      intro supported
      apply kept
      intro j hj
      have distinct : j ≠ i := by
        rintro rfl
        simpa [outside] using inCore j hj
      simpa [Function.update_of_ne distinct] using supported j hj
    have coefficient := MaskAction.conditional_coefficient U W hconj
      (Function.update T i true) L v
    simpa only [localTest, if_neg absent] using coefficient
  · rfl

end Nonadditivity.MaskIntersection
