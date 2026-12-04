import CapacityGap.WideAdmissible

noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open Filter Finset
open scoped Classical

theorem wide_finite_probability {p m : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (hm : Even m) (size : p^16 ≤ m) :
    1-(p:ℝ)/((p:ℝ)^2-1)-3*(m:ℝ)⁻¹ ≤
      ((univ.filter fun J : Forms p m => WideAdmissible J).card:ℝ)/Fintype.card (Forms p m) := by
  sorry

theorem wide_probability (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (tolerance : ℝ) (ht : 0<tolerance) :
    ∀ᶠ k : ℕ in atTop, 1-(p:ℝ)/((p:ℝ)^2-1)-tolerance ≤
      ((univ.filter fun J : Forms p (2*k) => WideAdmissible J).card:ℝ)/Fintype.card (Forms p (2*k)) := by
  sorry

end Nonadditivity.NonadditiveAdmissibility
