import CapacityGap.RandomMoment
import CapacityGap.NonadditiveMeanRadicalProbability
import CapacityGap.NonadditiveListProbability
import CapacityGap.NonadditiveFormTypical

/-! Finite counting bounds for the three tests on individual catalogue blocks.
The norm test is on the doubled operator, before taking an input expectation. -/
noncomputable section
namespace Nonadditivity.DeterministicFrequency

open Finset RandomForm
open scoped Classical Matrix.Norms.L2Operator

abbrev Forms (p b : ℕ) := UpperPairs (Fin b) → ZMod p

/-- The local norm threshold, written with a square root to cover even sizes directly. -/
def threshold (p b : ℕ) (α : ℝ) : ℝ :=
  Real.exp ((b : ℝ) ^ (7 / 8 : ℝ)) * Real.sqrt (1 + ((p : ℝ) - 1) * α^2)^b

def Passes {p b : ℕ} [Fact p.Prime] (α l : ℝ) (J : Forms p b) : Prop :=
  ‖RandomMoment.radialOperator J α‖ ≤ threshold p b α ∧
  NonadditiveMeanRadicalProbability.meanRadical J l ≤ Real.sqrt b ∧
  NonadditiveList.OnForm J (NonadditiveList.wordCutoff p)


theorem bad_fraction {p b : ℕ} [Fact p.Prime] (big : 10^8 ≤ Real.log (p : ℝ))
    (hb : p^4096 ≤ b) (even : Even b) {α l : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    let N := (ChartCore.singular (ZMod p) b)ᶜ
    (((N.filter (fun J => ¬Passes α l J)).card : ℝ) / N.card) ≤ 8 / Real.sqrt b := by
  sorry

end Nonadditivity.DeterministicFrequency
