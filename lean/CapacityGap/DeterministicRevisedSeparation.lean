import CapacityGap.DeterministicRevisedMaskRate
import CapacityGap.DeterministicRevisedAssembly

/-! Extensive classical-capacity gap for the explicit family, including the Bell rate. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

/-- The finite quantitative separation for the specified, ordered product of
flagged quantum channels. The same channel pair serves all separate codes. -/
theorem revised_capacity_gap {p H : ℕ} [Fact p.Prime] (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : revisedThresholdSize p ≤ 2*H) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) :
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo]) (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let R := m * (q.l * QIT.log2 ((p:ℝ)/Nat.sqrt p))
    P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p:ℝ)^12) ≤ R ∧
      R ≤ (tensorChannel P Q).chi := by
  intro xs P Q m R
  have hu : q.u ∈ Set.Icc 0 1 := ⟨q.u_pos.le, q.u_lt_one.le⟩
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  constructor
  · apply revised_bell_gap_of_good_bound big hm two hu hl
    intro r s
    have wide := wide_at_revised_threshold big hm
    have hmask := revised_kept_mask_rate two q big hm r
    have hdil := kept_dilation_rate wide two q s
    have η : 0 ≤ ((2*halfWidth p H : ℕ):ℝ)^(-(1/8:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (add_le_add hmask hdil).trans (by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (G p H q.u q.l) : (0:ℝ) ≤ G p H q.u q.l) η])
  · have hb := product_bell xs two q.l hl.1 hl.2
    simpa only [xs, ordered_size] using hb


/-- Revised Theorem S16 for an explicitly scheduled pair, at all separate blocklengths. -/
theorem revised_all_blocklengths (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : (period p ((p^128+1)/2))^2 ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.bounds p big)
    let two : (2 : ZMod p) ≠ 0 := NonadditiveForm.two_ne_zero (by linarith only [big])
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let bell := m * (q.l * QIT.log2 ((p : ℝ)/Nat.sqrt p))
    (Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
     Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H)) ∧
    (∀ r s : ℕ, normalizedPowerHolevo P.channel r + normalizedPowerHolevo Q.channel s +
      m/(2*(p : ℝ)^12) ≤ bell) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p : ℝ)^12) ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi := by
  intro q two xs P Q m bell
  have rates := revised_capacity_gap big size two q
  change P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p:ℝ)^12) ≤ bell ∧
    bell ≤ (tensorChannel P Q).chi at rates
  refine ⟨ordered_dimensions p H two q.l _ _, ?_, rates⟩
  intro r s
  exact (add_le_add_left (add_le_add (P.normalizedPowerHolevo_le_regularized r)
    (Q.normalizedPowerHolevo_le_regularized s)) _).trans rates.1

end Nonadditivity.DeterministicCatalogue
