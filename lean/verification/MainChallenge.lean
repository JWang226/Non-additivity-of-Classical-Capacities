import Nonadditivity.RegularizedHolevo

open Nonadditivity.ActualConsequences

/-- Theorem 1 in bits. The same two finite Kraus channels and their tensor product
witness both the one-use Holevo and regularized capacity inequalities. -/
theorem Nonadditivity.unassistedClassicalCapacitySeparation :
    ∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi ∧
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo := by
  sorry
