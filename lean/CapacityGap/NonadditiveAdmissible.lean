import CapacityGap.NonadditiveAdmissibleRates
import CapacityGap.NonadditiveAdmissibleProbability
import CapacityGap.NonadditiveScalingForms

/-! The exact admissible-form version of the quantitative Nonadditive theorem. -/
noncomputable section
namespace Nonadditivity
open Filter Topology NonadditiveAdmissibility
open scoped Classical

/-- With one positive margin fixed at the prime, every admissible form at
every sufficiently large even dimension gives a single pair satisfying the
entropy shortfall at every blocklength. The probability counts precisely
those admissible forms, among all independent upper-triangular entries. -/
theorem nonadditiveAdmissibleDilationSeparation (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p:ℝ)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (1 - (p:ℝ)/((p:ℝ)^2-1) - tolerance ≤
        ((Finset.univ.filter fun J : Forms p (2*k) => Admissible J (wordBound p)).card : ℝ) /
          Fintype.card (Forms p (2*k))) ∧
      ∀ J : Forms p (2*k), Admissible J (wordBound p) → Dilation.FormRates p (2*k) τ J := by
  obtain ⟨τ,pos,all⟩ := form_rates p big (wordBound p) (pow_pos (Fact.out : p.Prime).pos _)
  have grow : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (by decide : 0<2)) tendsto_id
  refine ⟨τ,pos,fun tolerance ht => eventually_atTop.mp ?_⟩
  filter_upwards [grow.eventually all, probability p big tolerance ht] with k rates count
  exact ⟨count, rates (even_two_mul k)⟩

/-- On each of the same admissible forms the capacity, Holevo and minimum
output entropy gaps are extensive in both input and full output qubit counts. -/
theorem nonadditiveAdmissibleExtensiveGaps (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p:ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ J : Forms p (2*k),
      Admissible J (wordBound p) → NonadditiveScaling.FormQubitGaps p (2*k) c J := by
  obtain ⟨τ,pos,rates⟩ := nonadditiveAdmissibleDilationSeparation p big
  obtain ⟨k₀,all⟩ := rates 1 zero_lt_one
  refine ⟨NonadditiveScaling.qubitCoefficient p τ, NonadditiveScaling.qubitCoefficient_pos p pos, ?_⟩
  filter_upwards [eventually_ge_atTop k₀] with k hk
  intro J hJ
  exact NonadditiveScaling.gaps_of_form_rates (even_two_mul k) big pos ((all k hk).2 J hJ)

end Nonadditivity
