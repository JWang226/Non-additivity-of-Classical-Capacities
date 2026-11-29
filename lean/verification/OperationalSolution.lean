import CapacityGap.Operational

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

namespace Nonadditivity.Verification

theorem oneUseImpliesCapacity :
    (∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi) →
    ∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo := by
  exact Operational.capacityNonadditivity_of_oneUseWitness

theorem strictThreshold (T S : FiniteQuantumChannel) (r : ℝ) :
    T.regularizedHolevo + S.regularizedHolevo < r ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ m k : ℕ,
        normalizedPowerHolevo T.channel m + normalizedPowerHolevo S.channel k + ε ≤ r := by
  exact Operational.strict_sum_iff_uniform_block_margin T S r

theorem finiteJointBlock (T S : FiniteQuantumChannel) :
    T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo ↔
      ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ m k : ℕ,
        normalizedPowerHolevo T.channel m + normalizedPowerHolevo S.channel k + ε ≤
          normalizedPowerHolevo (T.channel.tensor S.channel) n := by
  exact Operational.capacity_gap_iff_finite_block_margin T S

end Nonadditivity.Verification
