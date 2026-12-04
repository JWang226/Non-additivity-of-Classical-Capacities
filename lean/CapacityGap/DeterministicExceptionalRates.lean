import CapacityGap.DeterministicExceptional
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Bit accounting for the deterministic catalogue, with separate code lengths. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo

/-- An estimate at independently chosen positive blocklengths passes to the
sum of the two regularized Holevo capacities. Index zero denotes one use. -/
theorem regularized_gap_of_independent_lengths (P Q : FiniteQuantumChannel)
    {gap bell : ℝ}
    (h : ∀ r s, normalizedPowerHolevo P.channel r +
      normalizedPowerHolevo Q.channel s + gap ≤ bell) :
    P.regularizedHolevo + Q.regularizedHolevo + gap ≤ bell := by
  have hQ (r : ℕ) : Q.regularizedHolevo ≤ bell - gap - normalizedPowerHolevo P.channel r := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨s, rfl⟩
    linarith [h r s]
  have hP : P.regularizedHolevo ≤ bell - gap - Q.regularizedHolevo := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨r, rfl⟩
    linarith [hQ r]
  linarith

end Nonadditivity.DeterministicCatalogue
