import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped Kronecker Matrix Matrix.Norms.L2Operator ComplexOrder

theorem Nonadditivity.Verification.productMomentBound
    {V d ι : Type*} [Fintype V] [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (w : V → ℝ) (W : V → Matrix d d ℂ)
    (hB : (∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)).IsHermitian)
    (ρ : Matrix (ι → d) (ι → d) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∑ v : ι → V, (∏ j, w (v j)) *
      Complex.normSq (ρ * Matrix.of (fun (x y : ι → d) => ∏ j, W (v j) (x j) (y j))).trace) ≤
      ‖∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)‖ ^ Fintype.card ι := by
  sorry
