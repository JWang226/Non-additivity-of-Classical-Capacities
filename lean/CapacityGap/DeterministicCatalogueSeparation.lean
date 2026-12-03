import CapacityGap.DeterministicCatalogueMaskPassing
import CapacityGap.DeterministicChannelsKeptRate

/-! Extensive classical-capacity gap for the explicit family, including the Bell rate. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

/-- The finite quantitative separation for the specified, ordered product of
flagged quantum channels. The same channel pair serves all separate codes. -/
theorem explicit_capacity_gap {p H : ℕ} [Fact p.Prime] (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : thresholdSize p ≤ 2*H) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) :
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo]) (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let R := m * (q.l * QIT.log2 ((p:ℝ)/Nat.sqrt p))
    P.regularizedHolevo + Q.regularizedHolevo + m/(4*(p:ℝ)^128) ≤ R ∧
      R ≤ (tensorChannel P Q).chi := by
  intro xs P Q m R
  have hu : q.u ∈ Set.Icc 0 1 := ⟨q.u_pos.le, q.u_lt_one.le⟩
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  constructor
  · apply explicit_bell_gap_of_good_bound big hm two hu hl
    intro r s
    have wide : 1 < halfWidth p H :=
      (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide : 4096 ≠ 0)).trans_le (width_at_threshold big hm)
    have hmask := kept_mask_rate two q big hm r
    have hdil := kept_dilation_rate wide two q s
    have η : 0 ≤ ((2*halfWidth p H : ℕ):ℝ)^(-(1/8:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact (add_le_add hmask hdil).trans (by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (G p H q.u q.l) : (0:ℝ) ≤ G p H q.u q.l) η])
  · have hb := product_bell xs two q.l hl.1 hl.2
    simpa only [xs, ordered_size] using hb

end Nonadditivity.DeterministicCatalogue
