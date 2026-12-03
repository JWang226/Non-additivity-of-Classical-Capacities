import CapacityGap.SMRowShortfall
import CapacityGap.SMPhysicalRows

/-! The admissible-form capacity separation via independent row queries and
the two incompatible entropy rates in the Letter. -/
noncomputable section
namespace Nonadditivity
open Filter Topology NonadditiveAdmissibility
open scoped Classical

/-- With the prime fixed, the same positive margin works for every admissible
form at all sufficiently large even dimensions. Each form supplies one pair
whose rate bounds hold for all independently chosen blocklengths. -/
theorem smRowAdmissibleSeparation (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p:ℝ)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (1 - (p:ℝ)/((p:ℝ)^2-1) - tolerance ≤
        ((Finset.univ.filter fun J : Forms p (2*k) => Admissible J (wordBound p)).card : ℝ) /
          Fintype.card (Forms p (2*k))) ∧
      ∀ J : Forms p (2*k), Admissible J (wordBound p) → Dilation.FormRates p (2*k) τ J := by
  obtain ⟨q⟩ := QualitativeParameters.bounds p big
  have hL : 10^8 ≤ q.L := q.L_eq ▸ big
  have exclude : SMRowShortfall.CofinalExclusion q (wordBound p) :=
    SMPhysicalRows.no_near_sequence q hL (wordBound p)
  obtain ⟨τ,pos,all⟩ := SMRowShortfall.form_rates q hL (pow_pos (Fact.out : p.Prime).pos _) exclude
  have grow : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (by decide : 0<2)) tendsto_id
  refine ⟨τ,pos,fun tolerance ht => eventually_atTop.mp ?_⟩
  filter_upwards [grow.eventually all, probability p big tolerance ht] with k rates count
  exact ⟨count,rates (even_two_mul k)⟩

end Nonadditivity
