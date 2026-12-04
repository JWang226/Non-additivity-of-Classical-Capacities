import CapacityGap.WideAdmissibleProbability
import CapacityGap.SMSeparationBits
import CapacityGap.DeterministicChannelsForm
import CapacityGap.CatalogueWideTrial

/-! The explicit finite-size specialization of SM Theorem S6 for one
admissible form, using its all-powers moment directly. -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open CoreTensor Dilation LocalChart PhysicalSprinkling DeterministicCatalogue
open scoped Classical Matrix

/-- Every admissible form at width m ≥ p^16 gives a mask shortfall of
1/(2p) bits per coordinate and a joint gap of m/(4p). The channel
witnesses in FormRatesBits precede both blocklengths. -/
theorem wide_form_rates {p m : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (hm : Even m) (size : p^16 ≤ m) (J : Forms p m) (adm : WideAdmissible J) :
    FormRatesBits p m (1/(2*(p:ℝ))) J := by
  let q := Classical.choice (QualitativeParameters.wide_bounds p big)
  have two := odd_characteristic big
  obtain ⟨ker, ⟨X, moment⟩, cost, lists⟩ := (wide_estimates J q).mp adm
  let B := (ChartCore.matrix J).toBilin'
  have alt := ChartCore.matrix_isAlt J two
  have nondeg := alt.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun x hx => LinearMap.ker_eq_bot'.mp ker x (LinearMap.ext hx))
  obtain ⟨C,inc,reg,bound⟩ := NonadditiveMeanCore.complete_of_mean B alt.isRefl nondeg.1
    (show q.l ∈ Set.Icc 0 1 from ⟨by linarith only [q.retention_lo],by linarith only [q.retention_hi]⟩) cost
  let F : RecoveryFrame p m := {
    J := J, R := Fin (p^(m/2)), two_ne_zero := two, regular_form := nondeg,
    physical := X, cardinality := word_card p m hm, C := C, contains := inc, core_regular := reg,
    wordCount := p^m, wordCount_pos := pow_pos (Fact.out : p.Prime).pos _,
    lists := by
      intro c _ D _
      exact (Finset.card_le_univ _).trans (by
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _))) }
  have meanCost := bound 1
  rw [NonadditiveMeanCore.block_mean C inc] at meanCost
  simp only [Nat.cast_one,one_mul] at meanCost
  let ε := (m:ℝ)^(-(1/8:ℝ))
  let τ := Real.log 2/(2*(p:ℝ))
  have sz := wide_form_size big size
  have small : ε ≤ τ/2 := sz.2.2
  have remaining : ε+τ ≤ Real.log 2*sharpShortfall p := by
    have pos : 0 ≤ τ := by dsimp only [τ]; positivity
    have gain := mul_le_mul_of_nonneg_left (wide_double_shortfall big) (Real.log_pos one_lt_two).le
    have id : Real.log 2 * (2/(p:ℝ)) = 4*τ := by dsimp only [τ]; ring
    linarith only [gain,id,small,pos]
  have short : MaskShortfall J two nondeg X hm q.l (maskCeiling q) τ := by
    intro n
    let N := n+1
    let family (_ : Fin N) := F
    let Y := manyRepresentation (fun _ : Fin N => B) (fun _ => X)
    let hd := word_card p m hm
    intro ρ
    have rad := moment n ρ
    have raw := DeterministicEntropy.Physical.wide_mask_deficit family two Y
      (BlockCoordinates.cardinality N hd) q (by rwa [q.L_eq])
      ((pow_pos (Fact.out : p.Prime).pos 16).trans_le size) (Nat.succ_pos n) sz.1
      ρ ε (Real.rpow_nonneg (Nat.cast_nonneg m) _) (fun _ => meanCost) (fun _ => lists) (by
        dsimp only [dilationCeiling] at rad
        simpa only [add_comm ε] using rad)
    have eqU : (DeterministicEntropy.Physical.system family two Y (BlockCoordinates.cardinality N hd)).U =
        (fixedBlock J two nondeg X hm N).U := by
      funext v
      apply Subtype.ext
      exact (many_displacement_eq (fun _ : Fin N => B) (fun _ => alt) (fun _ => nondeg)
        (fun _ => X) v).trans (SprinklingChart.displacement_blocks B alt nondeg two X hd N v).symm
    dsimp only [MaskDerivative.mean, deficit, state] at raw
    rw [eqU] at raw
    apply raw.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    dsimp only [maskCeiling,dilationCeiling]
    linarith only [remaining]
  have result := (form_rates_of_shortfall J two nondeg X hm q τ short moment small).toBits
  convert result using 1
  dsimp [τ]
  field_simp [(Real.log_pos one_lt_two).ne']

/-- The typicality bound and the rates for every form in that same event,
with the margin fixed before the dimension and the two code lengths. -/
theorem wide_admissible_separation_bits (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (tolerance : ℝ) (ht : 0 < tolerance) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (1-(p:ℝ)/((p:ℝ)^2-1)-tolerance ≤
        ((Finset.univ.filter fun J : Forms p (2*k) => WideAdmissible J).card:ℝ) /
          Fintype.card (Forms p (2*k))) ∧
      ∀ J : Forms p (2*k), WideAdmissible J → FormRatesBits p (2*k) (1/(2*(p:ℝ))) J := by
  apply Filter.eventually_atTop.mp
  filter_upwards [wide_probability p big tolerance ht,Filter.eventually_ge_atTop (p^16)] with k prob width
  exact ⟨prob,fun J hJ => wide_form_rates big (even_two_mul k) (by omega) J hJ⟩

end Nonadditivity.NonadditiveAdmissibility
