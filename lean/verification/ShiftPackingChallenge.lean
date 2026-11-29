import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped Matrix MatrixOrder Kronecker
noncomputable section

theorem Nonadditivity.Verification.shiftPacking
    {M X : Type*} [Fintype M] [Fintype X] [AddCommGroup X] [DecidableEq M]
    (E : X → Matrix M M ℂ) (H : ℝ) (hH : 0 < H)
    (h0 : ∀ x, 0 ≤ E x) (h1 : ∀ x, E x ≤ 1) (hpack : (∑ x, E x) ≤ H • 1) :
    let P := fun s => ∑ x, E (x+s) ⊗ₖ ((E x).map (starRingEnd ℂ))
    (∀ s, 0 ≤ H⁻¹ • P s ∧ H⁻¹ • P s ≤ 1) ∧ (∑ s, H⁻¹ • P s) ≤ H • 1 := by
  sorry
