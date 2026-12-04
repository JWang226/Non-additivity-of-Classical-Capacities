import CapacityGap.DeterministicRevisedBounds
import CapacityGap.DeterministicRevisedRates
import CapacityGap.DeterministicChannelsKeptRate

/-! Assembly of the strengthened finite bound, allowing independent blocklengths
and arbitrary entanglement between the good and exceptional coordinates. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo
variable {p H : ℕ} [Fact p.Prime]

/-- The ordered-product estimate charges only the flagged outputs of exceptional
coordinates. The same exceptional set is used for both marginal channels. -/
theorem revised_bell_gap_of_good_bound (big : 10^8 ≤ Real.log (p:ℝ))
    (size : revisedThresholdSize p ≤ 2*H) (two : (2:ZMod p) ≠ 0) {α l : ℝ}
    (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    let xs := orderedBlocks p H
    let kept := xs.filter (fun a => !blockBad α l a)
    let R := l * QIT.log2 ((p:ℝ)/Nat.sqrt p)
    let err := 4*((2*halfWidth p H : ℕ):ℝ)^(-(1/8:ℝ))
    (∀ r s, normalizedPowerHolevo (maskProduct kept two l hl.1 hl.2).channel r +
        normalizedPowerHolevo (dilationProduct kept two).channel s ≤
        (G p H α l : ℝ)*(R - 1/(p:ℝ)^12 + err)) →
    (maskProduct xs two l hl.1 hl.2).regularizedHolevo +
        (dilationProduct xs two).regularizedHolevo + (2*H : ℕ)/(2*(p:ℝ)^12) ≤
        ((2*H : ℕ):ℝ)*R := by
  intro xs kept R err good
  let bad := blockBad (p := p) α l
  let removed := xs.filter bad
  let cost := QIT.log2 (p:ℝ) + 1 + QIT.log2 ((p:ℝ)-1)
  have hp := (Fact.out : p.Prime).pos
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have rootPos : (0:ℝ) < Nat.sqrt p := by exact_mod_cast Nat.sqrt_pos.mpr hp
  have nonneg : 0 ≤ R := mul_nonneg hl.1 (div_nonneg
    (Real.log_nonneg ((one_le_div rootPos).mpr (by exact_mod_cast Nat.sqrt_le_self p)))
    (Real.log_pos one_lt_two).le)
  have part : (G p H α l:ℝ) + E p H α l = (2*H:ℕ) := by
    exact_mod_cast coordinates_partition p H α l
  have count := (div_le_iff₀ (by exact_mod_cast size_positive_at_revised_threshold big size :
    (0:ℝ) < (2*H:ℕ))).mp (revised_exceptional_fraction big size ha hl)
  have width := width_at_revised_threshold big size
  have dim := product_output_bits removed two l hl.1 hl.2
  rw [show (removed.map WeylBlock.size).sum = _ from
    filtered_size H (wide_at_revised_threshold big size) α l] at dim
  apply regularized_gap_of_independent_lengths
  intro r s
  apply revised_catalogue_rate_gap (E := (E p H α l:ℝ)) (L := cost) (goodError := err)
    hp2 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith only [part, Nat.cast_nonneg (G p H α l) (α := ℝ)])
    (count.trans_eq (by ring)) nonneg (exceptional_bits_per_coordinate hp2)
    (revised_finite_size_error pp (by exact_mod_cast width))
  have mask := ordered_rate_le_good xs (fun a => a.mask two l hl.1 hl.2) bad r
  have dilation := ordered_rate_le_good xs (fun a => a.dilation two) bad s
  change normalizedPowerHolevo (maskProduct xs two l hl.1 hl.2).channel r ≤
    normalizedPowerHolevo (maskProduct kept two l hl.1 hl.2).channel r +
      2 * QIT.log2 (Fintype.card (maskProduct removed two l hl.1 hl.2).Output) at mask
  change normalizedPowerHolevo (dilationProduct xs two).channel s ≤
    normalizedPowerHolevo (dilationProduct kept two).channel s +
      2 * QIT.log2 (Fintype.card (dilationProduct removed two).Output) at dilation
  rw [show ((2*H:ℕ):ℝ) - E p H α l = G p H α l by linarith only [part]]
  change _ + _ = (E p H α l:ℝ)*cost at dim
  linarith only [mask, dilation, good r s, dim]

end Nonadditivity.DeterministicCatalogue
