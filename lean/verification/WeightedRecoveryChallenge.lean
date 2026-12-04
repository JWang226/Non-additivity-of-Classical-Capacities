import CapacityGap.CurrentWeightedForm

noncomputable section
namespace Nonadditivity.NonadditiveList
open RandomForm

theorem weighted_exceptional_fraction (p m : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    ((weightedExceptional p m).card:ℝ) / Fintype.card (UpperPairs (Fin m) → ZMod p) ≤
      Real.exp (-10*(m:ℝ)) := by
  sorry

end Nonadditivity.NonadditiveList
