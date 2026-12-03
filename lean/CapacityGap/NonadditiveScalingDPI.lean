import CapacityGap.FlagEntropy
import Nonadditivity.RegularizedHolevo
import QIT.Information.CQChannel
import QIT.Information.Entropy.MutualInformationDPI
import QIT.Information.Entropy.Holevo

/-! The universal input dimension bound in the channel model. The dimension
of the output may include arbitrarily large independent classical flags. -/

noncomputable section
namespace Nonadditivity.NonadditiveScaling

open Entropy Channels StateEnsembles RegularizedHolevo ActualConsequences
open scoped NNReal Matrix

variable {d o k I : Type*} [Fintype d] [DecidableEq d] [Fintype o] [DecidableEq o] [Fintype k]
  [Fintype I] [DecidableEq I]

private def toChannel (T : KrausChannel d o k) : QIT.Channel d o where
  map := QIT.MatrixMap.ofKraus T.kraus
  completelyPositive := QIT.MatrixMap.ofKraus_completelyPositive _
  tracePreserving := T.trace_map
  mapsPositive := T.map_posSemidef

private def asEnsemble (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (σ : I → DensityMatrix o) : QIT.Ensemble I o where
  probs i := ⟨w i, hw i⟩
  weights_sum := by
    apply NNReal.coe_injective
    exact (NNReal.coe_sum Finset.univ (fun i ↦ (⟨w i, hw i⟩ : ℝ≥0))).trans hs
  states i := FlagEntropy.toState (σ i)

omit [DecidableEq I] in
private theorem information_nats (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (σ : I → DensityMatrix o) :
    (asEnsemble w hw hs σ).holevoInformation * Real.log 2 =
      (DensityMatrix.mixture w hw hs σ).vonNeumann - ∑ i, w i * (σ i).vonNeumann := by
  have avg : (asEnsemble w hw hs σ).averageState = FlagEntropy.toState (DensityMatrix.mixture w hw hs σ) := by
    apply QIT.State.ext
    rw [QIT.Ensemble.averageState_matrix]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [QIT.Ensemble.holevoInformation_def, sub_mul, avg, FlagEntropy.toState_entropy, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change w i * (FlagEntropy.toState (σ i)).vonNeumann * Real.log 2 = _
  rw [mul_assoc, FlagEntropy.toState_entropy]

private theorem cq_information (E : QIT.Ensemble I d) :
    QIT.mutualInformation E.cqState = E.holevoInformation := by
  unfold QIT.mutualInformation QIT.Ensemble.holevoInformation
  rw [QIT.cqState_marginalA_vonNeumann, QIT.Ensemble.cqState_marginalB_eq_averageState,
    QIT.cqState_vonNeumann]
  ring

/-- A single channel cannot transmit more one-use Holevo information than
the logarithm of its input dimension, even if the output space is larger. -/
theorem holevo_le_log_input [Nonempty d] (T : KrausChannel d o k) :
    T.holevo ≤ Real.log (Fintype.card d) := by
  apply csSup_le
  · obtain ⟨ρ, hρ⟩ := T.outputs_nonempty
    exact ⟨_, singleton ρ hρ, rfl⟩
  rintro _ ⟨e, rfl⟩
  choose input hi using e.state_mem
  let D := toChannel T
  let E := asEnsemble e.weight e.weight_nonneg e.weight_sum input
  let E' := asEnsemble e.weight e.weight_nonneg e.weight_sum e.state
  have cq : (((QIT.Channel.idChannel (Fin e.size)).prod D).applyState E.cqState) = E'.cqState := by
    apply QIT.State.ext
    rw [QIT.applyState_id_prod_cqState_matrix, QIT.Ensemble.cqState_matrix]
    apply Finset.sum_congr rfl
    intro i _
    change _ • Matrix.kronecker _ (T.output (input i)).matrix =
      _ • Matrix.kronecker _ (e.state i).matrix
    rw [hi]
    rfl
  have dpi := QIT.mutualInformation_dataProcessing_local_channels_ge E.cqState
    (QIT.Channel.idChannel (Fin e.size)) D
  rw [cq, cq_information, cq_information] at dpi
  have bound := mul_le_mul_of_nonneg_right (dpi.trans E.holevo_le_log_card) Scalar.log_two_pos.le
  have z := information_nats e.weight e.weight_nonneg e.weight_sum e.state
  change E'.holevoInformation * Real.log 2 = e.information at z
  rw [z] at bound
  simpa [QIT.log2, Scalar.log_two_pos.ne'] using bound

/-- Input dimension bound in bits after arbitrary positive tensor powers. -/
theorem regularized_le_input (T : FiniteQuantumChannel) :
    T.regularizedHolevo ≤ Scalar.log2 (Fintype.card T.Input) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  have h := div_le_div_of_nonneg_right (holevo_le_log_input (positiveTensorPower T.channel n))
    Scalar.log_two_pos.le
  rw [positiveTensorIndex_card, Nat.cast_pow, Real.log_pow] at h
  apply (div_le_iff₀ (show 0 < ((n + 1 : ℕ) : ℝ) by positivity)).2
  exact h.trans_eq (by unfold Scalar.log2; ring)

end Nonadditivity.NonadditiveScaling
