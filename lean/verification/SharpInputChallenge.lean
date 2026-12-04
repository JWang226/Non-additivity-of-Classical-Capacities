import CapacityGap.DeterministicChannelsPartition

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Entropy StateEnsembles Operational RegularizedHolevo
open scoped BigOperators NNReal Kronecker

theorem ordered_rate_le_good_input {α : Type} (xs : List α) (f : α → FiniteQuantumChannel)
    (bad : α → Bool) (n : ℕ) :
    normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct ((xs.filter (fun x => !bad x)).map f)).channel n +
      2 * QIT.log2 (Fintype.card (channelProduct ((xs.filter bad).map f)).Input) := by
  sorry

theorem ordered_pair_input_cost {p : ℕ} [Fact p.Prime] (xs : List (WeylBlock p))
    (bad : WeylBlock p → Bool) (two : (2 : ZMod p) ≠ 0) (l : ℝ)
    (lo : 0 ≤ l) (hi : l ≤ 1) (r s : ℕ) :
    normalizedPowerHolevo (maskProduct xs two l lo hi).channel r +
        normalizedPowerHolevo (dilationProduct xs two).channel s ≤
      normalizedPowerHolevo (maskProduct (xs.filter (fun x => !bad x)) two l lo hi).channel r +
        normalizedPowerHolevo (dilationProduct (xs.filter (fun x => !bad x)) two).channel s +
        2 * (((xs.filter bad).map WeylBlock.size).sum : ℕ) * QIT.log2 p := by
  sorry

end Nonadditivity.DeterministicCatalogue
