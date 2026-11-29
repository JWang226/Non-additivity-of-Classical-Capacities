import Nonadditivity.RegularizedHolevo

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo Filter Topology

noncomputable def FrozenSelection.tensor (T S : FiniteQuantumChannel) : FiniteQuantumChannel :=
  FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)

/-- All varying pairs of separate blocklengths are tested before choosing the witnessing chart. -/
theorem Nonadditivity.Verification.finiteWitnessFromNoApproach {A : Type*} (size : A → ℕ)
    (T S : A → FiniteQuantumChannel) (hex : ∀ M, ∃ a, M ≤ size a)
    (h : ∀ (a : ℕ → A) (i j : ℕ → ℕ), Tendsto (fun k => size (a k)) atTop atTop →
      ¬ Tendsto (fun k => max 0 ((FrozenSelection.tensor (T (a k)) (S (a k))).chi -
        (normalizedPowerHolevo (T (a k)).channel (i k) +
         normalizedPowerHolevo (S (a k)).channel (j k)))) atTop (𝓝 0)) :
    ∃ a, (T a).regularizedHolevo + (S a).regularizedHolevo < (FrozenSelection.tensor (T a) (S a)).chi ∧
      (T a).regularizedHolevo + (S a).regularizedHolevo < (FrozenSelection.tensor (T a) (S a)).regularizedHolevo := by
  sorry
