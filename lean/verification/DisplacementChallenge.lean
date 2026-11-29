import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian

open scoped Matrix Kronecker

theorem Nonadditivity.Verification.bellDisplacement
    {d G : Type*} [Fintype d] [AddCommGroup G] (W : G → Matrix d d ℂ) (phase : G → G → ℂ)
    (hadd : ∀ u v, W u * W v = phase u v • W (u + v))
    (hadj : ∀ u, (W u)ᴴ = W (-u)) (a y z : G) :
    ((W y) ⊗ₖ ((W z).map (starRingEnd ℂ))) *ᵥ (fun ij : d × d => W a ij.1 ij.2) =
      (phase y a * phase (y + a) (-z)) • (fun ij : d × d => W (a + y - z) ij.1 ij.2) := by
  sorry
