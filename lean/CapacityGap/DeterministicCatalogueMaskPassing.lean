import CapacityGap.DeterministicRevisedMaskRate

/-! Finite separate mask capacity for the good subproduct of the specified catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open PhysicalSprinkling DeterministicFrequency ActualConsequences Channels RegularizedHolevo Entropy
open scoped ComplexOrder Matrix
variable {p : ℕ} [Fact p.Prime]

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 1400000 in
theorem passing_mask_rate {h n : ℕ} (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (big : 10^8 ≤ Real.log (p:ℝ)) (large : p^4096 ≤ 2*h) (hn : 0<n)
    (A : Fin n → Form (ZMod p) (2*h)) (pass : ∀ j, Passes q.u q.l (upper p (A j))) (r : ℕ) :
    let xs := List.ofFn fun j => (⟨h,A j⟩ : WeylBlock p)
    let lo : 0 ≤ q.l := by linarith only [q.retention_lo]
    let hi : q.l ≤ 1 := by linarith only [q.retention_hi]
    normalizedPowerHolevo (maskProduct xs two q.l lo hi).channel r ≤
      ((n*(2*h):ℕ):ℝ) * (q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p) -
        QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2 - 1/(p:ℝ)^128) := by
  intro xs lo hi
  have hp := (Fact.out : p.Prime).pos
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have width : p^128 ≤ 2*h := (Nat.pow_le_pow_right hp (by decide : 128 ≤ 4096)).trans large
  have deficit : 1/(p:ℝ)^128 ≤ 1/(p:ℝ)^12 := by
    apply one_div_le_one_div_of_le (pow_pos pp 12)
    exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by decide)
  exact (revised_passing_mask_rate two q big width hn A pass r).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left deficit _) (Nat.cast_nonneg _))

theorem kept_mask_rate {H : ℕ} (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (big : 10^8 ≤ Real.log (p:ℝ)) (hm : thresholdSize p ≤ 2*H) (r : ℕ) :
    let kept := (orderedBlocks p H).filter (fun a => !blockBad q.u q.l a)
    let lo : 0 ≤ q.l := by linarith only [q.retention_lo]
    let hi : q.l ≤ 1 := by linarith only [q.retention_hi]
    normalizedPowerHolevo (maskProduct kept two q.l lo hi).channel r ≤
      (G p H q.u q.l : ℝ) * (q.l * QIT.log2 ((p:ℝ)/Nat.sqrt p) -
        QIT.log2 (1+((p:ℝ)-1)*q.u^2)/2 - 1/(p:ℝ)^128) := by
  intro kept lo hi
  have w := width_at_threshold big hm
  have wide : 1 < halfWidth p H := (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide : 4096 ≠ 0)).trans_le w
  obtain ⟨n,A,eq,pass,nh⟩ := kept_presentation H wide q.u q.l
  have pos := good_positive big hm ⟨q.u_pos.le,q.u_lt_one.le⟩
    (show q.l ∈ Set.Icc 0 1 from ⟨lo,hi⟩)
  have hn : 0<n := by
    by_contra! he
    simp [show n=0 by omega] at nh
    omega
  change kept = _ at eq
  rw [eq, ← nh]
  exact passing_mask_rate two q big (by omega) hn A pass r

end Nonadditivity.DeterministicCatalogue
