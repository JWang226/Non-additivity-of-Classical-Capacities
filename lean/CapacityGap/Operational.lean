import Nonadditivity.HolevoRateLimit

/-! # Ordinary unassisted capacity in the regularized Holevo formulation

`FiniteQuantumChannel` packages finite nonempty input and output bases and a normalized
finite family of complex Kraus matrices. Its `chi` is in bits. Its `regularizedHolevo`
is the supremum over all positive tensor powers of the Holevo information per use.
Each block permits arbitrary input density matrices and all finite ensembles.
The coding-theorem identification with operational capacity is the HSW formula used in
the manuscript. The declarations here use its regularized Holevo side directly.
-/

noncomputable section

namespace Nonadditivity.Operational

open ActualConsequences RegularizedHolevo Channels Channels.KrausChannel
open Filter Topology

/-- Parallel composition of the two underlying finite Kraus channels. -/
def tensorChannel (T S : FiniteQuantumChannel) : FiniteQuantumChannel :=
  FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)

/-- The stronger conclusion of the manuscript, with one joint use on the right. -/
def OneUseWitness : Prop :=
  ∃ T S : FiniteQuantumChannel,
    T.regularizedHolevo + S.regularizedHolevo < (tensorChannel T S).chi

/-- Strict superadditivity of the regularized classical capacity for a finite pair. -/
def CapacityNonadditivity : Prop :=
  ∃ T S : FiniteQuantumChannel,
    T.regularizedHolevo + S.regularizedHolevo < (tensorChannel T S).regularizedHolevo

theorem capacityNonadditivity_of_oneUseWitness : OneUseWitness → CapacityNonadditivity := by
  rintro ⟨T, S, h⟩
  exact ⟨T, S, h.trans_le (tensorChannel T S).chi_le_regularizedHolevo⟩

/-- A real threshold strictly exceeds the sum of the individual capacities
iff it beats every pair of finite-block rates with one positive uniform margin.
The two individual blocklengths are independent. -/
theorem strict_sum_iff_uniform_block_margin (T S : FiniteQuantumChannel) (r : ℝ) :
    T.regularizedHolevo + S.regularizedHolevo < r ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ m k : ℕ,
        normalizedPowerHolevo T.channel m + normalizedPowerHolevo S.channel k + ε ≤ r := by
  constructor
  · intro h
    refine ⟨r - (T.regularizedHolevo + S.regularizedHolevo), sub_pos.mpr h, ?_⟩
    intro m k
    linarith [T.normalizedPowerHolevo_le_regularized m, S.normalizedPowerHolevo_le_regularized k]
  · rintro ⟨ε, hε, h⟩
    have hsum := T.normalizedPowerHolevo_tendsto.add S.normalizedPowerHolevo_tendsto
    have hub : T.regularizedHolevo + S.regularizedHolevo ≤ r - ε :=
      le_of_tendsto' hsum (fun n => by simpa [← le_sub_iff_add_le] using h n n)
    linarith

/-- A strict gap at the joint regularized capacity already has a finite joint
block beating every pair of separate block rates by the same positive amount.
All three indices count positive blocklengths, with index `n` meaning `n + 1` uses. -/
theorem capacity_gap_iff_finite_block_margin (T S : FiniteQuantumChannel) :
    T.regularizedHolevo + S.regularizedHolevo < (tensorChannel T S).regularizedHolevo ↔
      ∃ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ m k : ℕ,
        normalizedPowerHolevo T.channel m + normalizedPowerHolevo S.channel k + ε ≤
          normalizedPowerHolevo (tensorChannel T S).channel n := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ((tensorChannel T S).normalizedPowerHolevo_tendsto.eventually
      (lt_mem_nhds h)).exists
    exact ⟨n, (strict_sum_iff_uniform_block_margin T S _).mp hn⟩
  · rintro ⟨n, hn⟩
    exact ((strict_sum_iff_uniform_block_margin T S _).mpr hn).trans_le
      ((tensorChannel T S).normalizedPowerHolevo_le_regularized n)

open scoped Matrix Kronecker

private def regroupPairs (α β : Type*) : (n : ℕ) →
    PositiveTensorIndex (α × β) n ≃ PositiveTensorIndex α n × PositiveTensorIndex β n
  | 0 => Equiv.refl _
  | n + 1 => ((regroupPairs α β n).prodCongr (Equiv.refl _)).trans
      (Equiv.prodProdProdComm _ _ _ _)

section
variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

private theorem regroupPairs_kraus (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (n : ℕ) (k : PositiveTensorIndex (κ × η) n) (a : PositiveTensorIndex (ο × ν) n)
    (b : PositiveTensorIndex (ι × μ) n) :
    (positiveTensorPower (T.tensor S) n).kraus k a b =
      ((positiveTensorPower T n).tensor (positiveTensorPower S n)).kraus
        (regroupPairs κ η n k) (regroupPairs ο ν n a) (regroupPairs ι μ n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (positiveTensorPower (T.tensor S) n).kraus k.1 a.1 b.1 *
      (T.kraus k.2.1 a.2.1 b.2.1 * S.kraus k.2.2 a.2.2 b.2.2) = _
    rw [ih]
    exact mul_mul_mul_comm _ _ _ _

/-- The Holevo information of `n+1` parallel joint uses equals that of the tensor
of the two blocks. The input-basis shuffle preserves every entangled signal. -/
theorem paired_power_holevoBits [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) (n : ℕ) :
    (positiveTensorPower (T.tensor S) n).holevoBits =
      ((positiveTensorPower T n).tensor (positiveTensorPower S n)).holevoBits := by
  let A := positiveTensorPower (T.tensor S) n
  let ei := regroupPairs ι μ n
  let eo := regroupPairs ο ν n
  rw [← holevoBits_reindex A ei eo]
  apply holevoBits_eq_of_map_eq
  intro X
  symm
  apply map_eq_of_kraus_equiv _ _ (regroupPairs κ η n)
  intro k
  ext a b
  simpa only [Equiv.apply_symm_apply] using
    (regroupPairs_kraus T S n ((regroupPairs κ η n).symm k)
      ((regroupPairs ο ν n).symm a) ((regroupPairs ι μ n).symm b)).symm
end

/-- Zero-based index of `(k+1)` consecutive blocks of `(n+1)` uses each. -/
private def repeatedBlockIndex (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => repeatedBlockIndex n k + n + 1

private theorem repeatedBlockIndex_length (n k : ℕ) :
    repeatedBlockIndex n k + 1 = (n + 1) * (k + 1) := by
  induction k with
  | zero => simp [repeatedBlockIndex]
  | succ k ih =>
    change repeatedBlockIndex n k + n + 1 + 1 = (n + 1) * ((k + 1) + 1)
    rw [Nat.mul_succ, ← ih]
    omega

private def groupBlocks (α : Type*) (n : ℕ) : (k : ℕ) →
    PositiveTensorIndex α (repeatedBlockIndex n k) ≃
      PositiveTensorIndex (PositiveTensorIndex α n) k
  | 0 => Equiv.refl _
  | k + 1 => (positiveTensorSplit α (repeatedBlockIndex n k) n).trans
      ((groupBlocks α n k).prodCongr (Equiv.refl _))

section
variable {ι ο κ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

private theorem groupBlocks_kraus (T : KrausChannel ι ο κ) (n k : ℕ)
    (z : PositiveTensorIndex κ (repeatedBlockIndex n k))
    (a : PositiveTensorIndex ο (repeatedBlockIndex n k))
    (b : PositiveTensorIndex ι (repeatedBlockIndex n k)) :
    (positiveTensorPower T (repeatedBlockIndex n k)).kraus z a b =
      (positiveTensorPower (positiveTensorPower T n) k).kraus
        (groupBlocks κ n k z) (groupBlocks ο n k a) (groupBlocks ι n k b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (positiveTensorPower T (repeatedBlockIndex n k + n + 1)).kraus z a b = _
    rw [positiveTensorSplit_kraus]
    simp only [positiveTensorPower, tensor, Matrix.kroneckerMap_apply]
    rw [ih]
    rfl

private theorem blocked_power_holevoBits [Nonempty ι] [Nonempty ο]
    (T : KrausChannel ι ο κ) (n k : ℕ) :
    (positiveTensorPower (positiveTensorPower T n) k).holevoBits =
      (positiveTensorPower T (repeatedBlockIndex n k)).holevoBits := by
  let A := positiveTensorPower T (repeatedBlockIndex n k)
  let ei := groupBlocks ι n k
  let eo := groupBlocks ο n k
  rw [← holevoBits_reindex A ei eo]
  apply holevoBits_eq_of_map_eq
  intro X
  apply map_eq_of_kraus_equiv _ _ (groupBlocks κ n k)
  intro z
  ext a b
  simpa only [Equiv.apply_symm_apply] using
    (groupBlocks_kraus T n k ((groupBlocks κ n k).symm z)
      ((groupBlocks ο n k).symm a) ((groupBlocks ι n k).symm b)).symm
end

/-- One use of the blocked channel means `n+1` ordinary uses. -/
def blockChannel (T : FiniteQuantumChannel) (n : ℕ) : FiniteQuantumChannel :=
  FiniteQuantumChannel.ofKraus (positiveTensorPower T.channel n)

private theorem blocked_normalized_rate (T : FiniteQuantumChannel) (n k : ℕ) :
    normalizedPowerHolevo (blockChannel T n).channel k =
      ((n + 1 : ℕ) : ℝ) * normalizedPowerHolevo T.channel (repeatedBlockIndex n k) := by
  change (positiveTensorPower (positiveTensorPower T.channel n) k).holevoBits / _ = _
  rw [blocked_power_holevoBits, normalizedPowerHolevo, repeatedBlockIndex_length, Nat.cast_mul]
  field_simp

theorem regularizedHolevo_blockChannel (T : FiniteQuantumChannel) (n : ℕ) :
    (blockChannel T n).regularizedHolevo = ((n + 1 : ℕ) : ℝ) * T.regularizedHolevo := by
  have ht : Tendsto (repeatedBlockIndex n) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro M
    refine ⟨M, fun k hk => ?_⟩
    have hz := repeatedBlockIndex_length n k
    have hk' : k + 1 ≤ (n + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    omega
  apply tendsto_nhds_unique (blockChannel T n).normalizedPowerHolevo_tendsto
  rw [show normalizedPowerHolevo (blockChannel T n).channel = _ from
    funext (blocked_normalized_rate T n)]
  simpa only [Function.comp_def] using
    (T.normalizedPowerHolevo_tendsto.comp ht).const_mul (((n + 1 : ℕ) : ℝ))

/-- Product coding gives at least the sum of the regularized capacities.
This lower bound follows from finite-block product ensembles and the rate limits. -/
theorem regularizedHolevo_tensor_superadditive (T S : FiniteQuantumChannel) :
    T.regularizedHolevo + S.regularizedHolevo ≤ (tensorChannel T S).regularizedHolevo := by
  apply le_of_tendsto_of_tendsto' (T.normalizedPowerHolevo_tendsto.add S.normalizedPowerHolevo_tendsto)
    (tensorChannel T S).normalizedPowerHolevo_tendsto
  intro n
  change (positiveTensorPower T.channel n).holevoBits / ((n + 1 : ℕ) : ℝ) +
    (positiveTensorPower S.channel n).holevoBits / ((n + 1 : ℕ) : ℝ) ≤
    (positiveTensorPower (T.channel.tensor S.channel) n).holevoBits / ((n + 1 : ℕ) : ℝ)
  rw [← add_div, paired_power_holevoBits]
  exact div_le_div_of_nonneg_right ((positiveTensorPower T.channel n).holevoBits_tensor_superadditive
    (positiveTensorPower S.channel n)) (Nat.cast_nonneg _)

/-- Any strictly superadditive pair yields the manuscript's one-use form after
blocking both channels at a common length. The resulting pair is finite. -/
theorem oneUseWitness_of_capacityNonadditivity : CapacityNonadditivity → OneUseWitness := by
  rintro ⟨T, S, h⟩
  obtain ⟨n, hn⟩ := ((tensorChannel T S).normalizedPowerHolevo_tendsto.eventually
    (lt_mem_nhds h)).exists
  refine ⟨blockChannel T n, blockChannel S n, ?_⟩
  rw [regularizedHolevo_blockChannel, regularizedHolevo_blockChannel, ← mul_add]
  change T.regularizedHolevo + S.regularizedHolevo <
    (positiveTensorPower (T.channel.tensor S.channel) n).holevoBits / ((n + 1 : ℕ) : ℝ) at hn
  rw [paired_power_holevoBits] at hn
  exact (mul_comm _ _).trans_lt ((lt_div_iff₀ (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity)).mp hn)

theorem oneUseWitness_iff_capacityNonadditivity : OneUseWitness ↔ CapacityNonadditivity :=
  ⟨capacityNonadditivity_of_oneUseWitness, oneUseWitness_of_capacityNonadditivity⟩

end Nonadditivity.Operational
