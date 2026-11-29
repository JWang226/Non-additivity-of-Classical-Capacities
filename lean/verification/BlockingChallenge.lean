import Nonadditivity.RegularizedHolevo

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

namespace Nonadditivity.Verification

theorem blocking (T : FiniteQuantumChannel) (n : ℕ) :
    (FiniteQuantumChannel.ofKraus (positiveTensorPower T.channel n)).regularizedHolevo =
      ((n + 1 : ℕ) : ℝ) * T.regularizedHolevo := by
  sorry

theorem productLowerBound (T S : FiniteQuantumChannel) :
    T.regularizedHolevo + S.regularizedHolevo ≤
      (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo := by
  sorry

theorem oneUseIffRegularized :
    (∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi) ↔
    ∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo := by
  sorry

end Nonadditivity.Verification
