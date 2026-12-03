import CapacityGap.Operational
import QIT.Information.Entropy.Holevo
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

theorem catalogue_capacity_gap_of_good_blocks (Pbad Pgood Qbad Qgood : FiniteQuantumChannel)
    {p m E R goodError : ℝ} (hp : 2 ≤ p) (hm : 0 ≤ m) (hE : 0 ≤ E) (hEm : E ≤ m)
    (hcount : E ≤ 9 * m / p ^ 2048) (hR : 0 ≤ R) (hε : goodError ≤ 4 / p ^ 512)
    (hdim : QIT.log2 (Fintype.card Pbad.Output) + QIT.log2 (Fintype.card Qbad.Output)
      ≤ E * (QIT.log2 p + 1 + QIT.log2 (p - 1)))
    (hgood : ∀ r s, normalizedPowerHolevo Pgood.channel r +
      normalizedPowerHolevo Qgood.channel s ≤ (m - E) * (R - 1 / p ^ 128 + goodError)) :
    (Operational.tensorChannel Pbad Pgood).regularizedHolevo +
      (Operational.tensorChannel Qbad Qgood).regularizedHolevo + m / (4 * p ^ 128) ≤ m * R := by
  sorry

end Nonadditivity.DeterministicCatalogue
