import CapacityGap.FiniteGap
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

variable {p g : ℕ} [Fact p.Prime] (A : Chart p g) (Q : Bounds p)
local notation "m" => (2*g^2 : ℕ)
local notation "h" => Nat.sqrt p
local notation "U" => unitaries A

theorem separate (hg : 0<g) (ε η : ℝ) (he : 0<ε) (small : η≤ε/2)
    (hh : 0<h) (hhp : h≤p) (hl : 0≤Q.l) (hl1 : Q.l≤1)
    (short : A.shortfall Q.l (Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2) ε)
    (partner : ∀ n, (positiveTensorPower (SubsetCapacity.partner hh hhp U) n).holevo ≤
      (((n+1)*m:ℕ):ℝ)*(Real.log (1+Q.k*Q.u^2)/2+η))
    (joint : (m:ℝ)*Q.l*Real.log ((p:ℝ)/h) ≤
      ((Flagged.maskChannel Q.l hl hl1 U).tensor (SubsetCapacity.partner hh hhp U)).holevo) :
    ∃ T S : FiniteQuantumChannel, T.regularizedHolevo+S.regularizedHolevo<(tensorChannel T S).chi ∧
      T.regularizedHolevo+S.regularizedHolevo<(tensorChannel T S).regularizedHolevo := by
  letI : Nonempty (SubsetCapacity.Flag p h) := SubsetCapacity.nonempty_flags hhp
  let T := FiniteQuantumChannel.ofKraus (Flagged.maskChannel Q.l hl hl1 U)
  let S := FiniteQuantumChannel.ofKraus (SubsetCapacity.partner hh hhp U)
  let listRate := Real.log (1 + Q.k * Q.u^2) / 2
  let maskRate := Q.l * Q.theta - listRate
  have mask_bound (n : ℕ) :
      normalizedPowerHolevo T.channel n * Real.log 2 ≤ m * (maskRate - ε) :=
    normalized _ n m _ (MaskCapacity.all_rates A Q.l maskRate ε hl hl1 short n)
  have list_bound (n : ℕ) :
      normalizedPowerHolevo S.channel n * Real.log 2 ≤ m * (listRate + η) :=
    normalized _ n m _ (partner n)
  have bell_bound : (m : ℝ) * (maskRate + listRate) ≤ (tensorChannel T S).chi * Real.log 2 := by
    change _ ≤ ((Flagged.maskChannel Q.l hl hl1 U).tensor
      (SubsetCapacity.partner hh hhp U)).holevo / Real.log 2 * Real.log 2
    rw [div_mul_cancel₀ _ Scalar.log_two_pos.ne']
    simpa only [maskRate, sub_add_cancel, ← mul_assoc, Q.theta_eq, Q.root_eq] using joint
  obtain ⟨one_use, _⟩ := FiniteGap.fromUniformBounds T S m maskRate listRate ε η small
    mask_bound list_bound bell_bound
  have positive : 0 < (m : ℝ) * ε / (2 * Real.log 2) := by
    have := Scalar.log_two_pos
    positivity
  have strict : T.regularizedHolevo + S.regularizedHolevo < (tensorChannel T S).chi := by
    linarith only [positive.trans_le one_use]
  exact ⟨T, S, strict, strict.trans_le (tensorChannel T S).chi_le_regularizedHolevo⟩

end Nonadditivity.ActualPair
