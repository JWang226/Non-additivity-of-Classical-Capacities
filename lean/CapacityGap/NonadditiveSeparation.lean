import CapacityGap.ActualPair
import CapacityGap.DilationPowers
import CapacityGap.DilationBell

noncomputable section
namespace Nonadditivity.Dilation
open ActualConsequences Channels RegularizedHolevo

/-- Joint input and output dimensions, counting all reported flags. -/
theorem register_dimensions (p m : ℕ) [Fact p.Prime] (hm : Even m) :
    let d := Fin (p^(m/2))
    Fintype.card (d × d) = p^m ∧
      Fintype.card (((Fin m → Bool) × d) × ((Fin m → (ZMod p)ˣ) × d)) =
        (2*p*(p-1))^m := by
  obtain ⟨k, hk⟩ := hm
  have half : m/2 + m/2 = m := by omega
  have quantum : p^(m/2) * p^(m/2) = p^m := by rw [← pow_add, half]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, ZMod.card_units]
  refine ⟨quantum, ?_⟩
  rw [mul_pow, mul_pow, ← quantum]
  ac_rfl

/-- A uniform bound in nats passes to the model's regularized capacity in bits. -/
theorem cap_of_block_bounds (T : FiniteQuantumChannel) (B : ℝ)
    (blocks : ∀ n, normalizedPowerHolevo T.channel n * Real.log 2 ≤ B) :
    T.regularizedHolevo * Real.log 2 ≤ B := by
  apply (le_div_iff₀ Scalar.log_two_pos).mp
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  exact (le_div_iff₀ Scalar.log_two_pos).mpr (blocks n)

end Nonadditivity.Dilation
