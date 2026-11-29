import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped Kronecker Matrix

theorem Nonadditivity.Verification.productMoment {V d : Type*} [Fintype V] [Fintype d]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : V → ℝ) (W : V → Matrix d d ℂ)
    (ρ : Matrix (ι → d) (ι → d) ℂ) (hρ : ρ.IsHermitian) :
    (∑ v : ι → V, (∏ j, w (v j)) *
      Complex.normSq (ρ * Matrix.of (fun (x y : ι → d) => ∏ j, W (v j) (x j) (y j))).trace) =
    ((ρ ⊗ₖ ρ) * Matrix.of (fun (x y : (ι → d) × (ι → d)) =>
      ∏ j, (∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)) (x.1 j, x.2 j) (y.1 j, y.2 j))).trace.re := by
  sorry
