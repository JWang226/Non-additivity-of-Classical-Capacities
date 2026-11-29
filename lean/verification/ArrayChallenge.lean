import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-- Weighted contribution of a closed row array with zero pairings in a trace word. -/
theorem Nonadditivity.Verification.survivingArrays {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m b : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ X : Fin m → Fin (2*b) → K,
      if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, (∑ s, ∑ t,
        if s < t then X i s * X j t - X i t * X j s else 0) = 0) then
        ∏ i, z ^ (Finset.univ.filter (fun s => X i s ≠ 0)).card else 0) ≤
      (Fintype.card K : ℝ) ^ ((2*b)*(2*b)) *
        (1 + ((Fintype.card K : ℝ) - 1) * z^2) ^ (b*m) := by
  sorry
