import CapacityGap.NonadditiveAdmissibleClaim
import CapacityGap.NonadditiveFixedForm
import CapacityGap.NonadditiveMeanRadicalProbability
import CapacityGap.NonadditiveListForms

/-! Identify the explicit manuscript predicate with the physical Weyl
representation, mean radical and residual list estimates used in the proof. -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open CoreTensor QualitativeParameters
open scoped Classical Matrix

theorem iff_estimates {p m : ℕ} [Fact p.Prime] (J : Forms p m) (words : ℕ) (q : Bounds p) :
    Admissible J words ↔ LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ ∧
      (∃ X : Representation (ChartCore.matrix J).toBilin' (Fin (p^(m/2))),
        Dilation.SingleMoment _ X q.u (Dilation.dilationCeiling q + (m : ℝ)^(-(1/8 : ℝ)))) ∧
      NonadditiveMeanRadicalProbability.meanRadical J q.l ≤ Real.sqrt m ∧ NonadditiveList.OnForm J words := by
  simp only [Dilation.dilationCeiling, q.l_eq, q.u_eq, q.k_eq, q.root_eq]
  constructor
  · rintro ⟨reg, ⟨W, zero, mul, adj, tr, rad⟩, cost, lists⟩
    exact ⟨reg, ⟨⟨W,zero,mul,adj,tr⟩,rad⟩,cost,lists⟩
  · rintro ⟨reg, ⟨X, rad⟩, cost, lists⟩
    exact ⟨reg, ⟨X.W, X.zero, X.mul, X.adjoint, X.trace, rad⟩, cost, lists⟩

end Nonadditivity.NonadditiveAdmissibility
