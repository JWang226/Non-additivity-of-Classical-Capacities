import CapacityGap.Operational

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

namespace Nonadditivity.Verification

theorem blocking (T : FiniteQuantumChannel) (n : ℕ) :
    (FiniteQuantumChannel.ofKraus (positiveTensorPower T.channel n)).regularizedHolevo =
      ((n + 1 : ℕ) : ℝ) * T.regularizedHolevo := by
  exact Operational.regularizedHolevo_blockChannel T n

theorem productLowerBound (T S : FiniteQuantumChannel) :
    T.regularizedHolevo + S.regularizedHolevo ≤
      (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo := by
  exact Operational.regularizedHolevo_tensor_superadditive T S

theorem oneUseIffRegularized :
    (∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi) ↔
    ∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo := by
  exact Operational.oneUseWitness_iff_capacityNonadditivity

end Nonadditivity.Verification
