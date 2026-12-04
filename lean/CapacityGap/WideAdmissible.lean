import CapacityGap.CurrentWeightedForm
import CapacityGap.NonadditiveAdmissibleClaim
import CapacityGap.NonadditiveFixedForm

/-! Admissibility for the manuscript with weighted row laws on the residual Schur rectangles. -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility

/-- A nonsingular form with the all-powers Weyl moment bound, the one-use
mean-nullity bound, and simultaneous recovery for the prescribed rectangles. -/
def WideAdmissible {p m : ℕ} [Fact p.Prime] (J : Forms p m) : Prop :=
  let k : ℝ := Nat.sqrt p
  let l := ((p:ℝ)-k)/((p:ℝ)+k^2-2*k)
  let u := ((p:ℝ)-k)/(k*((p:ℝ)-1))
  let B := (ChartCore.matrix J).toBilin'
  LinearMap.ker B = ⊥ ∧
    (∃ X : CoreTensor.Representation B (Fin (p^(m/2))), Dilation.SingleMoment B X u
      (Real.log (1+((p:ℝ)-1)*u^2)/2 + (m:ℝ)^(-(1/8:ℝ)))) ∧
    NonadditiveMeanRadicalProbability.meanRadical J l ≤ Real.sqrt m ∧
    NonadditiveList.OnWeightedForm J (NonadditiveList.weightedWordCutoff p)

end Nonadditivity.NonadditiveAdmissibility
