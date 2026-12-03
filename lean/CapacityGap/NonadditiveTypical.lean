import CapacityGap.NonadditiveRestrictedPair
import CapacityGap.NonadditivePadding
import CapacityGap.NonadditiveEven

/-! The probability, rates and uniform entropy deficit of the mask and
random-dilation channels at every sufficiently large even coordinate count. -/

noncomputable section
namespace Nonadditivity
open Filter Topology

/-- With probability at least `1-p/(p²-1)-o(1)` over the alternating form,
one physical pair satisfies the separate and joint estimates at every
blocklength. The positive per-coordinate mask margin depends only on the prime. -/
theorem nonadditiveTypicalDilationSeparation (p : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ good : Finset (NonadditiveForm.Forms p (2*k)),
        1 - (p : ℝ)/((p : ℝ)^2-1) - tolerance ≤
          (good.card : ℝ)/Fintype.card (NonadditiveForm.Forms p (2*k)) ∧
        ∀ J ∈ good, Dilation.FormRates p (2*k) τ J := by
  classical
  let q := Classical.choice (QualitativeParameters.bounds p big)
  obtain ⟨ε, pos, uniform⟩ := NonadditiveForm.uniform_shortfall p big q
  obtain ⟨err, tend, likely⟩ := NonadditiveForm.good_probability p (by linarith only [big])
  have charts : ∀ᶠ k : ℕ in atTop, ∀ A : LocalChart.Chart p (NonadditiveForm.nextIndex k),
      A.shortfall q.l (Dilation.maskCeiling q) ε := NonadditiveForm.sqrt_tendsto.eventually uniform
  have padding := NonadditiveRestriction.padding_rates p (Dilation.maskCeiling q)
    (Dilation.dilationCeiling q) ε pos
  refine ⟨ε/2, half_pos pos, ?_⟩
  intro tolerance ht
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 0, tend.eventually (Iio_mem_nhds ht), charts, padding]
    with k hk herr hchart hpad
  refine ⟨NonadditiveForm.good p k, (sub_le_sub_left (le_of_lt herr) _).trans (likely k hk), ?_⟩
  intro J mem
  obtain ⟨regular, A, rfl⟩ := NonadditiveForm.mem_good.mp mem
  let e := NonadditiveForm.inclusion k
  have ker : LinearMap.ker (NonadditiveRestriction.form A e) = ⊥ := by
    simpa [ChartCore.singular, NonadditiveRestriction.form, e] using regular
  obtain ⟨mask, dil, small⟩ := hpad
  apply Dilation.restricted_form_rates (even_two_mul k) A e ker q ε (ε/2) (hchart A)
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using mask
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using dil
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [small]

end Nonadditivity
