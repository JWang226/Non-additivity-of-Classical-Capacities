import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

open scoped Kronecker Matrix

theorem Nonadditivity.Moment.twoCopy_identity {V d : Type*} [Fintype V] [Fintype d]
    (w : V → ℝ) (W : V → Matrix d d ℂ) (ρ : Matrix d d ℂ) (hρ : ρ.IsHermitian) :
    (∑ v, w v * Complex.normSq (ρ * W v).trace) =
      ((ρ ⊗ₖ ρ) * (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ))).trace.re := by
  sorry
