import CapacityGap.FiniteGap
import Nonadditivity.RegularizedHolevo

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

theorem Nonadditivity.Verification.uniformBoundsImplyGap
    (T S : FiniteQuantumChannel) (m : ℕ) (U V δ η : ℝ) (herr : η ≤ δ / 2)
    (hT : ∀ n, normalizedPowerHolevo T.channel n * Real.log 2 ≤ m * (U - δ))
    (hS : ∀ n, normalizedPowerHolevo S.channel n * Real.log 2 ≤ m * (V + η))
    (hBell : (m : ℝ) * (U + V) ≤
      (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi * Real.log 2) :
    (m : ℝ) * δ / (2 * Real.log 2) ≤
      (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi
        - T.regularizedHolevo - S.regularizedHolevo ∧
    (m : ℝ) * δ / (2 * Real.log 2) ≤
      (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo
        - T.regularizedHolevo - S.regularizedHolevo := by
  exact Nonadditivity.FiniteGap.fromUniformBounds T S m U V δ η herr hT hS hBell
