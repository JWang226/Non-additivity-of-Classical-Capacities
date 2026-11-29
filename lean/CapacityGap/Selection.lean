import CapacityGap.Operational

/-! Turning a sequence contradiction into a uniform choice of finite channels.
The form is chosen before either separate encoder's blocklength. -/
noncomputable section
namespace Nonadditivity.Selection

open ActualConsequences RegularizedHolevo Operational Filter Topology

/-- A positive tail margin at every pair of blocklengths is equivalent to
excluding every sequence of growing charts and near-saturating block rates.
Taking the positive part also treats blocks that exceed the benchmark. -/
theorem uniformMargin_iff_noApproach {A : Type*} (size : A → ℕ)
    (T S : A → FiniteQuantumChannel) (r : A → ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ a, M ≤ size a → ∀ i j,
      normalizedPowerHolevo (T a).channel i + normalizedPowerHolevo (S a).channel j + ε ≤ r a) ↔
    (∀ (a : ℕ → A) (i j : ℕ → ℕ), Tendsto (fun k => size (a k)) atTop atTop →
      ¬ Tendsto (fun k => max 0 (r (a k) - (normalizedPowerHolevo (T (a k)).channel (i k) +
        normalizedPowerHolevo (S (a k)).channel (j k)))) atTop (𝓝 0)) := by
  constructor
  · rintro ⟨ε, hε, M, h⟩ a i j hg hlim
    have htail := (tendsto_atTop.1 hg) M
    have hpos : ε ≤ (0:ℝ) := ge_of_tendsto hlim (htail.mono (fun k hk =>
      (show ε ≤ r (a k) - (normalizedPowerHolevo (T (a k)).channel (i k) +
        normalizedPowerHolevo (S (a k)).channel (j k)) by linarith only [h _ hk (i k) (j k)]).trans
        (le_max_right _ _)))
    exact hε.not_ge hpos
  · intro noApproach
    by_contra h
    push Not at h
    have small (k : ℕ) := h (1 / ((k:ℝ) + 1)) (by positivity) k
    choose a ha i j hbad using small
    have ht : Tendsto (fun k => size (a k)) atTop atTop :=
      tendsto_atTop_mono ha tendsto_id
    apply noApproach a i j ht
    refine squeeze_zero (fun k => le_max_left _ _) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    apply max_le (by positivity)
    linarith only [hbad k]

/-- Excluding near saturation for arbitrary varying blocklengths gives an
actual finite witnessing pair whenever admissible chart sizes are unbounded. -/
theorem separation_of_noApproach {A : Type*} (size : A → ℕ) (T S : A → FiniteQuantumChannel)
    (hex : ∀ M, ∃ a, M ≤ size a)
    (h : ∀ (a : ℕ → A) (i j : ℕ → ℕ), Tendsto (fun k => size (a k)) atTop atTop →
      ¬ Tendsto (fun k => max 0 ((tensorChannel (T (a k)) (S (a k))).chi -
        (normalizedPowerHolevo (T (a k)).channel (i k) +
        normalizedPowerHolevo (S (a k)).channel (j k)))) atTop (𝓝 0)) :
    ∃ a, (T a).regularizedHolevo + (S a).regularizedHolevo < (tensorChannel (T a) (S a)).chi ∧
         (T a).regularizedHolevo + (S a).regularizedHolevo <
           (tensorChannel (T a) (S a)).regularizedHolevo := by
  obtain ⟨ε, hε, M, hM⟩ := (uniformMargin_iff_noApproach size T S
    (fun a => (tensorChannel (T a) (S a)).chi)).2 h
  obtain ⟨a, ha⟩ := hex M
  have gap := (strict_sum_iff_uniform_block_margin (T a) (S a) _).2 ⟨ε, hε, hM a ha⟩
  exact ⟨a, gap, gap.trans_le (tensorChannel (T a) (S a)).chi_le_regularizedHolevo⟩

end Nonadditivity.Selection
