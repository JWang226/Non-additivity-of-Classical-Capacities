import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
open Finset
open scoped Classical

/-- The exceptional set quantifies over every list family on the same linear map. -/
theorem Nonadditivity.Verification.listRecovery
    {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (q r ℓ k : ℕ) [Fintype (V →ₗ[K] (Fin q → K))] :
    let bad := univ.filter (fun A : V →ₗ[K] (Fin q → K) =>
      ∃ D : Fin q → Finset K, (∀ i, (D i).card ≤ ℓ) ∧
        Fintype.card K ^ k < (univ.filter fun x : V =>
          A x ∈ univ.filter (fun y : Fin q → K => r ≤ (univ.filter fun i => y i ∈ D i).card)).card)
    (bad.card : ℝ) / Fintype.card (V →ₗ[K] (Fin q → K)) ≤
      ((2:ℝ)^Fintype.card K)^q * (Fintype.card V : ℝ)^k *
        ((2:ℝ)^q * (ℓ^r * (Fintype.card K : ℝ)^(q-r)) / (Fintype.card K : ℝ)^q)^k := by
  sorry
