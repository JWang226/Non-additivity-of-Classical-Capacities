import CapacityGap.NonadditiveScalingForms
import CapacityGap.NonadditiveTypical

/-! All three extensive gaps for a uniform alternating form at each
sufficiently large even coordinate count. -/

noncomputable section
namespace Nonadditivity

/-- At every sufficiently large even size, a fraction at least
`1 - p/(p²-1) - tolerance` of forms yields a single pair for which the
capacity, Holevo and minimum output entropy gaps are all linear in both
qubit counts. The positive coefficient is independent of size and tolerance. -/
theorem nonadditiveTypicalExtensiveGaps (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∃ good : Finset (NonadditiveForm.Forms p (2*k)),
        1 - (p : ℝ)/((p : ℝ)^2-1) - tolerance ≤
          (good.card : ℝ)/Fintype.card (NonadditiveForm.Forms p (2*k)) ∧
        ∀ J ∈ good, NonadditiveScaling.FormQubitGaps p (2*k) c J := by
  obtain ⟨τ, hτ, tail⟩ := nonadditiveTypicalDilationSeparation p big
  refine ⟨NonadditiveScaling.qubitCoefficient p τ, NonadditiveScaling.qubitCoefficient_pos p hτ, ?_⟩
  intro tolerance positive
  obtain ⟨k₀, size⟩ := tail tolerance positive
  refine ⟨k₀, ?_⟩
  intro k hk
  obtain ⟨good, mass, rates⟩ := size k hk
  exact ⟨good, mass, fun J mem => NonadditiveScaling.gaps_of_form_rates (even_two_mul k) big hτ (rates J mem)⟩

end Nonadditivity
