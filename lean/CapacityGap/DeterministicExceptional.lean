import CapacityGap.Operational
import CapacityGap.QITState
import Nonadditivity.HolevoBits
import Mathlib.Data.Matrix.Basis
import QIT.Information.AlickiFannesWinter
import QIT.Information.Entropy.ConditionalEntropyConcavity
import QIT.Information.Entropy.Holevo

/-! Exceptional quantum outputs in the deterministic catalogue argument.
Entropy and mutual information in this file are measured in bits. -/

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open scoped BigOperators

/-- Discarding the exceptional output costs at most twice its log dimension,
even when each codeword is entangled across the good and exceptional systems. -/
theorem holevo_le_marginal_add_two_log_card {ι E G : Type*}
    [Fintype ι] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
    (ensemble : QIT.Ensemble ι (E × G)) :
    ensemble.holevoInformation ≤ ensemble.marginalBipartiteB.holevoInformation +
      2 * QIT.log2 (Fintype.card E) := by
  classical
  let L := QIT.log2 (Fintype.card E)
  have h₁ := ensemble.averageState.conditionalEntropy_le_log_card_left
  rw [QIT.State.conditionalEntropy_eq] at h₁
  have h₂ (i : ι) : -L ≤ (ensemble.states i).vonNeumann -
      (ensemble.states i).marginalB.vonNeumann :=
    (ensemble.states i).conditionalEntropy_neg_log_card_left_le
  have weights : (∑ i, (ensemble.probs i).toReal) = 1 := by
    exact_mod_cast ensemble.weights_sum
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left (h₂ i) (ensemble.probs i).coe_nonneg)
  simp only [← Finset.sum_mul, weights, one_mul, mul_sub, Finset.sum_sub_distrib] at hsum
  simp only [QIT.Ensemble.holevoInformation, QIT.Ensemble.marginalBipartiteB_averageState,
    QIT.Ensemble.marginalBipartiteB_probs, QIT.Ensemble.marginalBipartiteB_states]
  dsimp [L] at hsum
  linarith

open Channels Entropy StateEnsembles
open scoped Kronecker

variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]

private theorem partialTraceA_zero (a b : Type*) [Fintype a] :
    QIT.partialTraceA (a := a) (b := b) 0 = 0 := by
  ext i j
  simp [QIT.partialTraceA]

omit [DecidableEq E] [DecidableEq G] in
/-- On arbitrary inputs, tracing out the first output of a product channel
is exactly the good channel applied to the second input marginal. -/
theorem partialTraceA_tensor_map (T : KrausChannel A E K) (S : KrausChannel B G H)
    (X : Matrix (A × B) (A × B) ℂ) :
    QIT.partialTraceA ((T.tensor S).map X) = S.map (QIT.partialTraceA X) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [KrausChannel.map_zero, partialTraceA_zero E G, partialTraceA_zero A B, KrausChannel.map_zero]
  | h_add X Y hX hY => simp only [KrausChannel.map_add, QIT.partialTraceA_add, hX, hY]
  | h_std_basis i j x =>
    obtain ⟨a, b⟩ := i
    obtain ⟨a', b'⟩ := j
    rw [← mul_one x, ← Matrix.single_kronecker_single, KrausChannel.tensor_map]
    let U := Matrix.single a a' x
    let V := Matrix.single b b' (1 : ℂ)
    change QIT.partialTraceA (Matrix.kronecker (T.map U) (S.map V)) =
      S.map (QIT.partialTraceA (Matrix.kronecker U V))
    rw [QIT.partialTraceA_kronecker (T.map U) (S.map V),
      QIT.partialTraceA_kronecker U V, KrausChannel.trace_map]
    exact (S.map_smul _ _).symm

private def vendorMarginal (ρ : DensityMatrix (E × G)) : DensityMatrix G :=
  let σ := (FlagEntropy.toState ρ).marginalB
  ⟨σ.matrix, σ.pos, σ.trace_eq_one⟩

private def vendorToQIT {outputs : Set (DensityMatrix G)}
    (e : Ensemble outputs) : QIT.Ensemble (Fin e.size) G where
  probs i := ⟨e.weight i, e.weight_nonneg i⟩
  weights_sum := by
    apply NNReal.eq
    simpa only [NNReal.coe_sum, NNReal.coe_one] using e.weight_sum
  states i := FlagEntropy.toState (e.state i)

private theorem vendor_average {outputs : Set (DensityMatrix G)} (e : Ensemble outputs) :
    (vendorToQIT e).averageState = FlagEntropy.toState e.average := by
  apply QIT.State.ext
  change (∑ i, (⟨e.weight i, e.weight_nonneg i⟩ : NNReal) • (e.state i).matrix) =
    ∑ i, (e.weight i : ℂ) • (e.state i).matrix
  rfl

private theorem vendor_information {outputs : Set (DensityMatrix G)} (e : Ensemble outputs) :
    (vendorToQIT e).holevoInformation * Real.log 2 = e.information := by
  simp only [QIT.Ensemble.holevoInformation, vendor_average, sub_mul, Finset.sum_mul,
    FlagEntropy.toState_entropy, Ensemble.information]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change e.weight i * (FlagEntropy.toState (e.state i)).vonNeumann * Real.log 2 = _
  rw [mul_assoc, FlagEntropy.toState_entropy]

private def goodEnsemble (T : KrausChannel A E K) (S : KrausChannel B G H)
    (e : Ensemble (T.tensor S).outputs) : Ensemble S.outputs where
  size := e.size
  weight := e.weight
  weight_nonneg := e.weight_nonneg
  weight_sum := e.weight_sum
  state i := vendorMarginal (e.state i)
  state_mem i := by
    obtain ⟨ρ, hρ⟩ := e.state_mem i
    refine ⟨vendorMarginal ρ, ?_⟩
    rw [← hρ]
    apply DensityMatrix.ext
    exact (partialTraceA_tensor_map T S ρ.matrix).symm

/-- The normalized Holevo supremum over all output ensembles of two actual
Kraus channels obeys the exceptional-output penalty in bits. -/
theorem tensor_holevoBits_le_good_add_two_log_card [Nonempty A] [Nonempty B] [Nonempty G]
    (T : KrausChannel A E K) (S : KrausChannel B G H) :
    (T.tensor S).holevoBits ≤ S.holevoBits + 2 * QIT.log2 (Fintype.card E) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [KrausChannel.holevoBits_def, KrausChannel.holevoBits_def, div_le_iff₀ hlog,
    add_mul, div_mul_cancel₀ _ hlog.ne']
  obtain ⟨ρ, hρ⟩ := (T.tensor S).outputs_nonempty
  change sSup (Set.range (fun e : Ensemble (T.tensor S).outputs => e.information)) ≤ _
  apply csSup_le
  · exact ⟨(StateEnsembles.singleton ρ hρ).information, StateEnsembles.singleton ρ hρ, rfl⟩
  rintro _ ⟨e, rfl⟩
  let g := goodEnsemble T S e
  have h := holevo_le_marginal_add_two_log_card (vendorToQIT e)
  have hg : (vendorToQIT e).marginalBipartiteB = vendorToQIT g := rfl
  rw [hg] at h
  have h' := mul_le_mul_of_nonneg_right h hlog.le
  rw [vendor_information e, add_mul] at h'
  have hg' : g.information ≤ S.holevo :=
    le_csSup (information_bddAbove S.outputs) ⟨g, rfl⟩
  exact h'.trans (add_le_add ((vendor_information g).le.trans hg') le_rfl)

open RegularizedHolevo

/-- In a positive tensor power, the exceptional penalty per use is independent
of the blocklength and of entanglement across repetitions. -/
theorem normalized_tensor_le_good_add_two_log_card
    [Nonempty A] [Nonempty B] [Nonempty E] [Nonempty G]
    (T : KrausChannel A E K) (S : KrausChannel B G H) (n : ℕ) :
    normalizedPowerHolevo (T.tensor S) n ≤ normalizedPowerHolevo S n +
      2 * QIT.log2 (Fintype.card E) := by
  have h := tensor_holevoBits_le_good_add_two_log_card (positiveTensorPower T n)
    (positiveTensorPower S n)
  rw [positiveTensorIndex_card] at h
  simp only [QIT.log2, Nat.cast_pow, Real.log_pow] at h ⊢
  unfold normalizedPowerHolevo
  rw [Operational.paired_power_holevoBits, div_le_iff₀ (by positivity)]
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  convert h using 1
  ring

end Nonadditivity.DeterministicCatalogue
