import CapacityGap.CatalogueSharpDilation
import CapacityGap.CatalogueWideMaskRate
import CapacityGap.CatalogueCurrentSites
import CapacityGap.CatalogueSharpInputPenalty
import CapacityGap.CatalogueSharpCharges
import CapacityGap.DeterministicExceptionalRates
import CapacityGap.OneShotWideParameters

/-! Evaluate the rates of both fixed channels, including exceptional blocks
and padding, before separately taking the two capacity suprema. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo
variable {p H : ℕ} [Fact p.Prime]

theorem wide_capacity_gap (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H)
    (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) :
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo]) (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H:ℕ)
    let bell := m*(q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p))
    P.regularizedHolevo + Q.regularizedHolevo + m*sharpShortfall p/2 ≤ bell ∧
      bell ≤ (tensorChannel P Q).chi := by
  intro xs P Q m bell
  let h := halfWidth p H
  let b := 2*h
  let R := q.l*QIT.log2 ((p:ℝ)/Nat.sqrt p)
  let E : ℝ := currentExceptional p H q.u q.l
  let G : ℝ := currentKept p H q.u q.l
  let bad := currentBlockBad (p:=p) q.u q.l
  let keep := xs.filter (fun a => !bad a)
  have ha : q.u ∈ Set.Icc 0 1 := ⟨q.u_pos.le,q.u_lt_one.le⟩
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo],by linarith only [q.retention_hi]⟩
  have width := selected_current_width big size
  have wide : 1<h := by have := (wide_width_scale big width).2.2; dsimp [h]; omega
  have ⟨mpos,count⟩ := current_exceptional_fraction big size ha hl
  have part : G+E=m := by
    dsimp only [G,E,m]
    exact_mod_cast current_partition p H q.u q.l
  have gpos := current_good_positive big size ha hl
  obtain ⟨n,A,he,pass,ns⟩ := current_presentation H wide q.u q.l
  change keep = _ at he
  change n*b = currentKept p H q.u q.l at ns
  have hn : 0<n := by by_contra! empty; simp [show n=0 by omega] at ns; omega
  have hR : 0 ≤ R := by
    have W := (OneShotParameters.wide_parameters q big).1
    exact mul_nonneg hl.1 W.le
  refine ⟨?_,by simpa only [xs,ordered_size] using product_bell xs two q.l hl.1 hl.2⟩
  apply regularized_gap_of_independent_lengths
  intro r s
  let good := normalizedPowerHolevo (maskProduct keep two q.l hl.1 hl.2).channel r +
    normalizedPowerHolevo (dilationProduct keep two).channel s
  have passing : good ≤ (m-E)*(R+2*(4*QIT.log2 p/Real.sqrt (b:ℝ))-sharpShortfall p) := by
    have mask := wide_passing_mask_rate two q big width hn A pass r
    have dil := sharp_dilation_rate two q (by omega : 0<h) A (fun j => (pass j).1) s
    dsimp only [good]
    rw [he]
    have multiply : ((n*b:ℕ):ℝ)=m-E := by
      rw [ns]; change G=m-E; linarith only [part]
    apply (add_le_add mask dil).trans_eq
    change ((n*b:ℕ):ℝ)*_+((n*b:ℕ):ℝ)*_ = _
    rw [multiply]
    dsimp only [R,b,h]
    push_cast
    ring
  have exceptional := ordered_pair_input_cost xs bad two q.l hl.1 hl.2 r s
  rw [show ((xs.filter bad).map WeylBlock.size).sum = _ from current_filtered_size H wide q.u q.l] at exceptional
  have hm : 0 < m := Nat.cast_pos.mpr mpos
  exact sharp_catalogue_charge big width hm.le (Nat.cast_nonneg _) hR
    ((div_le_iff₀ hm).mp count) passing exceptional

end Nonadditivity.DeterministicCatalogue
