import Nonadditivity.RegularizedHolevo

open Nonadditivity.ActualConsequences

/-- Finite-channel quantitative consequence of the supplement, measured in bits. -/
theorem Nonadditivity.quantitativeCapacitySeparation :
    let p : ℕ := 1209 * 2 ^ 2886 + 1
    ∀ m : ℕ, Even m → Real.exp (512 * (p : ℝ)) ≤ (m : ℝ) →
      ∃ T S : FiniteQuantumChannel,
        Fintype.card T.Input = p ^ (m / 2) ∧ Fintype.card S.Input = p ^ (m / 2) ∧
        (m : ℝ) * 211 / 10 ^ 477 < (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi
          - T.regularizedHolevo - S.regularizedHolevo ∧
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo
          - T.regularizedHolevo - S.regularizedHolevo < (m : ℝ) * 36203 / 100 := by
  sorry
