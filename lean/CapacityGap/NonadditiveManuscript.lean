import CapacityGap.NonadditiveAdmissible

/-! Theorem S9 of nonadditive.tex, using the Letter's shortfall in bits per coordinate. -/

namespace Nonadditivity

open NonadditiveAdmissibility
open scoped Classical

/-- One positive shortfall in bits works for every sufficiently large even size.
The frequency and both conclusions refer to the same admissibility predicate.
In FormRates the entropy bound uses nats, so its argument is δ times log 2. -/
theorem nonadditiveManuscriptSeparation (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
        (1 - (p : ℝ) / ((p : ℝ)^2 - 1) - tolerance ≤
          ((Finset.univ.filter fun J : Forms p (2*k) => Admissible J (wordBound p)).card : ℝ) /
            Fintype.card (Forms p (2*k))) ∧
        ∀ J : Forms p (2*k), Admissible J (wordBound p) →
          Dilation.FormRates p (2*k) (δ * Real.log 2) J ∧
          NonadditiveScaling.FormQubitGaps p (2*k) (NonadditiveScaling.qubitCoefficient p (δ * Real.log 2)) J := by
  obtain ⟨τ, positive, all⟩ := nonadditiveAdmissibleDilationSeparation p big
  refine ⟨τ / Real.log 2, div_pos positive Scalar.log_two_pos, ?_⟩
  rw [div_mul_cancel₀ _ Scalar.log_two_pos.ne']
  intro tolerance ht
  obtain ⟨k₀, large⟩ := all tolerance ht
  refine ⟨k₀, fun k hk => ⟨(large k hk).1, ?_⟩⟩
  intro J admissible
  have rates := (large k hk).2 J admissible
  exact ⟨rates, NonadditiveScaling.gaps_of_form_rates (even_two_mul k) big positive rates⟩

end Nonadditivity
