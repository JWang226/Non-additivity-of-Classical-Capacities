import CapacityGap.Operational
import CapacityGap.MaskCapacity
import CapacityGap.SubsetCapacity
import CapacityGap.QualitativeParameters

/-! Assemble rates in nats into the two regularized inequalities in bits,
using the same mask channel and conjugated list channel throughout. -/
noncomputable section
namespace Nonadditivity.ActualPair
open LocalChart ChartPresentation Channels ActualConsequences RegularizedHolevo Operational QualitativeParameters
open scoped Classical Matrix

theorem normalized {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    (T : KrausChannel a b c) (n m : ℕ) (R : ℝ)
    (full : (positiveTensorPower T n).holevo ≤ (((n+1)*m:ℕ):ℝ)*R) :
    normalizedPowerHolevo T n * Real.log 2 ≤ (m:ℝ)*R := by
  change (positiveTensorPower T n).holevo / Real.log 2 / (n + 1 : ℕ) * Real.log 2 ≤ _
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ Scalar.log_two_pos.ne']
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using full

end Nonadditivity.ActualPair
