import Nonadditivity.RegularizedHolevo

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

namespace Nonadditivity.Verification

theorem oneUseImpliesCapacity :
    (∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi) →
    ∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo := by
  sorry

theorem strictThreshold (T S : FiniteQuantumChannel) (r : ℝ) :
    T.regularizedHolevo + S.regularizedHolevo < r ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ m k : ℕ,
        normalizedPowerHolevo T.channel m + normalizedPowerHolevo S.channel k + ε ≤ r := by
  sorry

theorem finiteJointBlock (T S : FiniteQuantumChannel) :
    T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo ↔
      ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ m k : ℕ,
        normalizedPowerHolevo T.channel m + normalizedPowerHolevo S.channel k + ε ≤
          normalizedPowerHolevo (T.channel.tensor S.channel) n := by
  sorry

end Nonadditivity.Verification
