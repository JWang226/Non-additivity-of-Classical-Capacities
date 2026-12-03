import CapacityGap.Moment
noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate Matrix.Norms.L2Operator ComplexOrder
namespace Nonadditivity.DeterministicEntropy
variable {ι V d : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Fintype d] [DecidableEq d]

theorem heterogeneous_good_moment {C : ℝ} (w : ι → V → ℝ) (W : ι → V → Matrix d d ℂ)
    (hB : ∀ j, (∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)).IsHermitian)
    (good : ∀ j, ‖∑ u, (w j u : ℂ) • ((W j u) ⊗ₖ (W j u)ᴴ)‖ ≤ C)
    (ρ : Entropy.DensityMatrix (ι → d)) :
    (∑ v : ι → V, (∏ j, w j (v j)) *
      Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => W j (v j))).trace) ≤ C^Fintype.card ι := by
  sorry

end Nonadditivity.DeterministicEntropy
