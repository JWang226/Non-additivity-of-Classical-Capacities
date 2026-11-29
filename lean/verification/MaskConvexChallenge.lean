import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fintype.BigOperators

noncomputable section

theorem Nonadditivity.Verification.maskConvex
    {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → ℝ)
    (h : let δ := fun (g : (I → Bool) → ℝ) i b =>
            g (Function.update b i true) - g (Function.update b i false)
         ∀ i j b, i ≠ j → 0 ≤ δ (δ f i) j b) :
    ConvexOn ℝ (Set.Icc 0 1) (fun p => ∑ b, (∏ i, if b i then p else 1-p) * f b) := by
  sorry
