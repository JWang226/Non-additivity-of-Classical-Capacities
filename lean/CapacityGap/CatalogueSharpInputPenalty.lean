import CapacityGap.DeterministicChannelsPartition
import QIT.Information.CQChannel
import QIT.Information.Entropy.MutualInformationDPI

/-! The exceptional factors can be retained as noiseless inputs during the
entropy estimate and processed afterwards. This charges only their input
dimensions, including when the encoded states entangle all the factors. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open ActualConsequences Channels Entropy StateEnsembles Operational RegularizedHolevo
open scoped BigOperators NNReal Kronecker

private def qChannel (T : FiniteQuantumChannel) : QIT.Channel T.Input T.Output where
  map := QIT.MatrixMap.ofKraus T.channel.kraus
  completelyPositive := QIT.MatrixMap.ofKraus_completelyPositive _
  tracePreserving := T.channel.trace_map
  mapsPositive := T.channel.map_posSemidef

/-- Simulation by input and output processing, with arbitrary reference systems
allowed in parallel copies. -/
private structure Processing (T S : FiniteQuantumChannel) where
  before : QIT.Channel T.Input S.Input
  after : QIT.Channel S.Output T.Output
  applies : ∀ X, T.channel.map X = after.map (S.channel.map (before.map X))

private def Processing.tensor {T S U V : FiniteQuantumChannel}
    (a : Processing T S) (b : Processing U V) :
    Processing (tensorChannel T U) (tensorChannel S V) where
  before := a.before.prod b.before
  after := a.after.prod b.after
  applies := by
    change ∀ X : Matrix (T.Input × U.Input) (T.Input × U.Input) ℂ,
      (T.channel.tensor U.channel).map X = (a.after.prod b.after).map
        ((S.channel.tensor V.channel).map ((a.before.prod b.before).map X))
    intro X
    induction X using Matrix.induction_on' with
    | h_zero =>
      simp only [KrausChannel.map_zero, map_zero]
    | h_add X Y hX hY =>
      simp only [KrausChannel.map_add, map_add, hX, hY]
    | h_std_basis i j x =>
      obtain ⟨i, k⟩ := i
      obtain ⟨j, l⟩ := j
      have single : Matrix.single (i,k) (j,l) x = Matrix.kronecker
          (Matrix.single i j x) (Matrix.single k l (1 : ℂ)) := by
        simp only [Matrix.kronecker, Matrix.single_kronecker_single, mul_one]
      rw [single, QIT.Channel.prod_map_kronecker]
      erw [KrausChannel.tensor_map T.channel U.channel, KrausChannel.tensor_map S.channel V.channel]
      let M := Matrix.single i j x
      let N := Matrix.single k l (1 : ℂ)
      change Matrix.kronecker (T.channel.map M) (U.channel.map N) =
        (a.after.prod b.after).map (Matrix.kronecker
          (S.channel.map (a.before.map M)) (V.channel.map (b.before.map N)))
      rw [QIT.Channel.prod_map_kronecker, a.applies M, b.applies N]

private def Processing.power {T S : FiniteQuantumChannel} (h : Processing T S) :
    (n : ℕ) → Processing (blockChannel T n) (blockChannel S n)
  | 0 => h
  | n + 1 => (h.power n).tensor h

private def qEnsemble {o : Type*} [Fintype o] [DecidableEq o]
    {states : Set (DensityMatrix o)} (e : Ensemble states) :
    QIT.Ensemble (Fin e.size) o where
  probs i := ⟨e.weight i, e.weight_nonneg i⟩
  weights_sum := by
    apply NNReal.coe_injective
    exact (NNReal.coe_sum Finset.univ (fun i ↦ (⟨e.weight i, e.weight_nonneg i⟩ : ℝ≥0))).trans e.weight_sum
  states i := FlagEntropy.toState (e.state i)

private theorem qEnsemble_information {o : Type*} [Fintype o] [DecidableEq o]
    {states : Set (DensityMatrix o)} (e : Ensemble states) :
    (qEnsemble e).holevoInformation * Real.log 2 = e.information := by
  have avg : (qEnsemble e).averageState = FlagEntropy.toState e.average := by
    apply QIT.State.ext
    rfl
  rw [QIT.Ensemble.holevoInformation_def, sub_mul, avg, FlagEntropy.toState_entropy,
    Finset.sum_mul, Ensemble.information]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change e.weight i * (FlagEntropy.toState (e.state i)).vonNeumann * Real.log 2 = _
  rw [mul_assoc, FlagEntropy.toState_entropy]

private theorem cq_chi {ι o : Type*} [Fintype ι] [DecidableEq ι] [Fintype o]
    [DecidableEq o] (e : QIT.Ensemble ι o) :
    QIT.mutualInformation e.cqState = e.holevoInformation := by
  unfold QIT.mutualInformation QIT.Ensemble.holevoInformation
  rw [QIT.cqState_marginalA_vonNeumann, QIT.Ensemble.cqState_marginalB_eq_averageState,
    QIT.cqState_vonNeumann]
  ring

private theorem Processing.chi_le {T S : FiniteQuantumChannel} (h : Processing T S) :
    T.chi ≤ S.chi := by
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  apply csSup_le
  · obtain ⟨ρ, hρ⟩ := T.channel.outputs_nonempty
    exact ⟨_, singleton ρ hρ, rfl⟩
  rintro _ ⟨e, rfl⟩
  choose input hi using e.state_mem
  let lift (i : Fin e.size) : DensityMatrix S.Input :=
    let σ := h.before.applyState (FlagEntropy.toState (input i))
    ⟨σ.matrix, σ.pos, σ.trace_eq_one⟩
  let g : Ensemble S.channel.outputs :=
    ⟨e.size, e.weight, e.weight_nonneg, e.weight_sum, fun i => S.channel.output (lift i),
      fun i => ⟨lift i, rfl⟩⟩
  have cq : (((QIT.Channel.idChannel (Fin e.size)).prod h.after).applyState
      (qEnsemble g).cqState) = (qEnsemble e).cqState := by
    apply QIT.State.ext
    rw [QIT.applyState_id_prod_cqState_matrix, QIT.Ensemble.cqState_matrix]
    apply Finset.sum_congr rfl
    intro i _
    change _ • Matrix.kronecker _ (h.after.map (S.channel.map
      (h.before.map (input i).matrix))) = _ • Matrix.kronecker _ (e.state i).matrix
    rw [← h.applies, ← hi i]
    rfl
  have dpi := QIT.mutualInformation_dataProcessing_local_channels_ge (qEnsemble g).cqState
    (QIT.Channel.idChannel (Fin e.size)) h.after
  rw [cq, cq_chi, cq_chi] at dpi
  have vendor := mul_le_mul_of_nonneg_right dpi (Real.log_pos one_lt_two).le
  rw [qEnsemble_information, qEnsemble_information] at vendor
  exact vendor.trans (le_csSup (information_bddAbove S.channel.outputs) ⟨g, rfl⟩)

private theorem id_map {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) :
    (QIT.Channel.idChannel d).map X = X := by
  simp [QIT.Channel.idChannel, QIT.MatrixMap.ofKraus]

private def Processing.refl (T : FiniteQuantumChannel) : Processing T T :=
  ⟨QIT.Channel.idChannel _, QIT.Channel.idChannel _, fun _ => by rw [id_map, id_map]⟩

private def inputIdentity (T : FiniteQuantumChannel) : FiniteQuantumChannel :=
  .ofKraus (KrausChannel.identity (ι := T.Input))

private def retainInput (T : FiniteQuantumChannel) (bad : Bool) : FiniteQuantumChannel :=
  if bad then inputIdentity T else T

private def simulateRetained (T : FiniteQuantumChannel) :
    (bad : Bool) → Processing T (retainInput T bad)
  | false => Processing.refl T
  | true => by
    change Processing T (inputIdentity T)
    refine ⟨QIT.Channel.idChannel _, qChannel T, fun X => ?_⟩
    change T.channel.map X = T.channel.map ((KrausChannel.identity (ι := T.Input)).map
      ((QIT.Channel.idChannel T.Input).map X))
    rw [id_map X, KrausChannel.identity_map]

private def simulateProduct {α : Type} (f : α → FiniteQuantumChannel) (bad : α → Bool) :
    (xs : List α) → Processing (channelProduct (xs.map f))
      (channelProduct (xs.map (fun x => retainInput (f x) (bad x))))
  | [] => Processing.refl _
  | x :: xs => (simulateRetained (f x) (bad x)).tensor (simulateProduct f bad xs)

private theorem identity_output_card (xs : List FiniteQuantumChannel) :
    Fintype.card (channelProduct (xs.map inputIdentity)).Output =
      Fintype.card (channelProduct xs).Input := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Fintype.card (x.Input × (channelProduct (xs.map inputIdentity)).Output) =
      Fintype.card (x.Input × (channelProduct xs).Input)
    simp only [Fintype.card_prod, ih]

/-- At every positive blocklength, delaying the exceptional channels charges
twice the logarithm of their input dimension per use. -/
theorem ordered_rate_le_good_input {α : Type} (xs : List α) (f : α → FiniteQuantumChannel)
    (bad : α → Bool) (n : ℕ) :
    normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct ((xs.filter (fun x => !bad x)).map f)).channel n +
      2 * QIT.log2 (Fintype.card (channelProduct ((xs.filter bad).map f)).Input) := by
  let f' := fun x => retainInput (f x) (bad x)
  have pre : normalizedPowerHolevo (channelProduct (xs.map f)).channel n ≤
      normalizedPowerHolevo (channelProduct (xs.map f')).channel n :=
    div_le_div_of_nonneg_right (((simulateProduct f bad xs).power n).chi_le) (by positivity)
  have keep : (xs.filter (fun x => !bad x)).map f' = (xs.filter (fun x => !bad x)).map f := by
    apply List.map_congr_left
    intro x hx
    have inactive := (List.mem_filter.mp hx).2
    cases h : bad x <;> simp_all [f', retainInput]
  have exc : (xs.filter bad).map f' = ((xs.filter bad).map f).map inputIdentity := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    simp [f', retainInput, (List.mem_filter.mp hx).2]
  have bound := ordered_rate_le_good xs f' bad n
  rw [keep, exc, identity_output_card] at bound
  exact pre.trans bound

/-- The two input-dimension costs add to twice the base-two logarithm of the joint
exceptional input, for arbitrary independent mask and dilation blocklengths. -/
theorem ordered_pair_input_cost {p : ℕ} [Fact p.Prime] (xs : List (WeylBlock p))
    (bad : WeylBlock p → Bool) (two : (2 : ZMod p) ≠ 0) (l : ℝ)
    (lo : 0 ≤ l) (hi : l ≤ 1) (r s : ℕ) :
    normalizedPowerHolevo (maskProduct xs two l lo hi).channel r +
        normalizedPowerHolevo (dilationProduct xs two).channel s ≤
      normalizedPowerHolevo (maskProduct (xs.filter (fun x => !bad x)) two l lo hi).channel r +
        normalizedPowerHolevo (dilationProduct (xs.filter (fun x => !bad x)) two).channel s +
        2 * (((xs.filter bad).map WeylBlock.size).sum : ℕ) * QIT.log2 p := by
  let removed := xs.filter bad
  let P := maskProduct removed two l lo hi
  let Q := dilationProduct removed two
  have dim := (product_dimensions removed two l lo hi).1
  change Fintype.card (P.Input × Q.Input) = _ at dim
  rw [Fintype.card_prod] at dim
  have logs : QIT.log2 (Fintype.card P.Input) + QIT.log2 (Fintype.card Q.Input) =
      ((removed.map WeylBlock.size).sum : ℝ) * QIT.log2 p := by
    unfold QIT.log2
    rw [← add_div, ← Real.log_mul (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := P.Input)))
      (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Q.Input))), ← Nat.cast_mul, dim,
      Nat.cast_pow, Real.log_pow]
    ring
  have mask := ordered_rate_le_good_input xs (fun x => x.mask two l lo hi) bad r
  have dil := ordered_rate_le_good_input xs (fun x => x.dilation two) bad s
  change normalizedPowerHolevo (maskProduct xs two l lo hi).channel r ≤
    normalizedPowerHolevo (maskProduct _ two l lo hi).channel r + 2 * QIT.log2 (Fintype.card P.Input) at mask
  change normalizedPowerHolevo (dilationProduct xs two).channel s ≤
    normalizedPowerHolevo (dilationProduct _ two).channel s + 2 * QIT.log2 (Fintype.card Q.Input) at dil
  change _ ≤ _ + _ + 2 * ((removed.map WeylBlock.size).sum : ℝ) * QIT.log2 p
  linarith only [logs, mask, dil]

end Nonadditivity.DeterministicCatalogue
