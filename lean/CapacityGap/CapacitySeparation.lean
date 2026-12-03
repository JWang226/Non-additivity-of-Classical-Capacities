import CapacityGap.CapacityClaim
import CapacityGap.NonadditiveSeparation
import CapacityGap.PhysicalBell

/-! One finite pair witnessing both strict capacity inequalities. -/
noncomputable section
namespace Nonadditivity
open ActualConsequences

/-- Use the proposition elaborated in the channel model's original import context. -/
elab "capacitySeparationStatement%" : term => do
  return (← Lean.getConstInfo ``Nonadditivity.ActualPair.statement).type.bindingDomain!

theorem unassistedClassicalCapacitySeparation : capacitySeparationStatement% := by
  obtain ⟨p, hp, big⟩ := QualitativeParameters.exists_prime
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc, g, family⟩ := nonadditiveDilationSeparation p big
  obtain ⟨_, _, _, _, P, Q, _, _, _, _, separate, _, bell⟩ := family g le_rfl
  let T := FiniteQuantumChannel.ofKraus P
  let S := FiniteQuantumChannel.ofKraus Q
  let J := FiniteQuantumChannel.ofKraus (P.tensor Q)
  have margin : 0 < ((2*(g+1)^2 : ℕ) : ℝ)*c := by positivity
  have strict : T.regularizedHolevo + S.regularizedHolevo < J.chi :=
    (lt_add_of_pos_right _ margin).trans_le (separate.trans bell)
  exact ⟨T, S, strict, strict.trans_le J.chi_le_regularizedHolevo⟩

end Nonadditivity
