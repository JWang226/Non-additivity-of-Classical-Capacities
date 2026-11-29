import Nonadditivity.EntropyMixtures
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Finset Nonadditivity.Entropy
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
variable {K V d : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype V] [DecidableEq V] [Fintype d] [DecidableEq d] [Nonempty d]

theorem Nonadditivity.Verification.recoveryInformation {q : ℕ} (hq : 0 < q) (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x=1)
    (ρ : V → DensityMatrix d) (f : Fin q → V →ₗ[K] K)
    (E : Fin q → K → Matrix d d ℂ) (h₀ : ∀ i y, 0 ≤ E i y) (h₁ : ∀ i y, E i y ≤ 1)
    (L B H ω : ℝ) (hL : L = Real.log (Fintype.card K)) (hpos : 0<L)
    (hB : 0<B) (hH : 1≤H) (hω : 0≤ω) (smallH : Real.log H ≤ L/2)
    (pack : ∀ i, ∑ y, E i y ≤ (H*Real.exp ω) • (1 : Matrix d d ℂ))
    (hc : ∀ D : Fin q → Finset K, (∀ i, ((D i).card:ℝ) ≤ Real.exp (7*L/8)) →
      ((univ.filter (fun x : V => (9:ℝ)/100*q ≤ (univ.filter (fun i => f i x ∈ D i)).card)).card:ℝ) ≤ B) :
    let e := fun i x => 1-((ρ x).matrix*E i (f i x)).trace.re;
    -((Real.log 2/3)*(200*B)) - (Module.finrank K V:ℝ) *
      (ω + Real.log 2 + (3*L/q)*(∑ x, p x*(∑ i, e i x))) ≤
      (DensityMatrix.mixture p hp hs ρ).vonNeumann - (∑ x, p x*(ρ x).vonNeumann) - shannon p/3 := by
  sorry
