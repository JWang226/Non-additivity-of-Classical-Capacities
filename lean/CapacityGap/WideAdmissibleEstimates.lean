import CapacityGap.WideAdmissible

noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility

theorem wide_estimates {p m : ℕ} [Fact p.Prime] (J : Forms p m) (q : QualitativeParameters.Bounds p) :
    WideAdmissible J ↔ LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ ∧
      (∃ X : CoreTensor.Representation (ChartCore.matrix J).toBilin' (Fin (p^(m/2))),
        Dilation.SingleMoment _ X q.u (Dilation.dilationCeiling q + (m:ℝ)^(-(1/8:ℝ)))) ∧
      NonadditiveMeanRadicalProbability.meanRadical J q.l ≤ Real.sqrt m ∧
      NonadditiveList.OnWeightedForm J (NonadditiveList.weightedWordCutoff p) := by
  simp only [WideAdmissible, Dilation.dilationCeiling, q.l_eq, q.u_eq, q.k_eq, q.root_eq]

end Nonadditivity.NonadditiveAdmissibility
