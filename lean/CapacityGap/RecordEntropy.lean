import QIT.Information.Entropy.ConditionalEntropyConcavity

/-! The two entropy inequalities used with the Fourier coefficient register.
The purification orbit and the coefficient ensemble share their average
density matrix. The words need not be independent. -/
noncomputable section
namespace Nonadditivity.RecordEntropy
open QIT
variable {I W A B : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem marginal_holevo (E : QIT.Ensemble I (A × B)) :
    E.marginalBipartiteB.holevoInformation ≤ E.holevoInformation := by
  have h := QIT.State.conditionalEntropy_concave E
  simp only [QIT.State.conditionalEntropy_eq, mul_sub,Finset.sum_sub_distrib] at h
  simp only [QIT.Ensemble.holevoInformation_def, QIT.Ensemble.marginalBipartiteB_averageState,
    QIT.Ensemble.marginalBipartiteB_probs, QIT.Ensemble.marginalBipartiteB_states]
  linarith only [h]

/-- Tracing out the purifying copy bounds the observed entropy gain by the
entropy of the word distribution. Zero probabilities cause no exceptions. -/
theorem word_entropy (orbit : QIT.Ensemble I (A × B)) (coeff : QIT.Ensemble W (A × B))
    (same : orbit.averageState = coeff.averageState)
    (pure : ∀ w, (coeff.states w).vonNeumann = 0)
    (gain : ℝ) (h : gain = orbit.marginalBipartiteB.holevoInformation) :
    gain ≤ -(∑ w, QIT.xlog2 (coeff.probs w)) := by
  rw [h]
  apply (marginal_holevo orbit).trans
  have bound := QIT.Ensemble.vonNeumann_average_le_shannon_add_sum coeff
  simp only [pure, mul_zero, Finset.sum_const_zero, add_zero] at bound
  rw [QIT.Ensemble.holevoInformation_def, same]
  exact (sub_le_self _ (Finset.sum_nonneg (fun i _ => mul_nonneg (orbit.probs i).coe_nonneg
    (QIT.State.vonNeumann_nonneg _)))).trans bound

omit [DecidableEq W] in
/-- Twice the entropy of the memory bounds the information carried by any
ensemble whose two average marginals have that entropy. -/
theorem memory_upper (E : QIT.Ensemble W (A × B)) (S : ℝ)
    (left : E.averageState.marginalA.vonNeumann = S) (right : E.averageState.marginalB.vonNeumann = S) :
    E.holevoInformation ≤ 2*S := by
  have dpi := QIT.mutualInformation_dataProcessing_local_channels_ge E.averageState
    (QIT.State.terminalMeasureChannel A) (QIT.State.terminalMeasureChannel B)
  rw [QIT.State.mutualInformation_punit_punit_eq_zero] at dpi
  change 0 ≤ E.averageState.marginalA.vonNeumann + E.averageState.marginalB.vonNeumann -
    E.averageState.vonNeumann at dpi
  rw [left,right] at dpi
  rw [QIT.Ensemble.holevoInformation_def]
  have pos := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (E.probs i).coe_nonneg
    (QIT.State.vonNeumann_nonneg (E.states i)))
  linarith only [dpi,pos]

end Nonadditivity.RecordEntropy
