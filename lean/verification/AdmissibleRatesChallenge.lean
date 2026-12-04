import CapacityGap.WideAdmissible
import CapacityGap.SMSeparationBits

noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open Dilation
open scoped Classical

theorem wide_form_rates {p m : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (hm : Even m) (size : p^16 ≤ m) (J : Forms p m) (adm : WideAdmissible J) :
    FormRatesBits p m (1/(2*(p:ℝ))) J := by
  sorry

theorem wide_admissible_separation_bits (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (tolerance : ℝ) (ht : 0 < tolerance) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (1-(p:ℝ)/((p:ℝ)^2-1)-tolerance ≤
        ((Finset.univ.filter fun J : Forms p (2*k) => WideAdmissible J).card:ℝ) /
          Fintype.card (Forms p (2*k))) ∧
      ∀ J : Forms p (2*k), WideAdmissible J → FormRatesBits p (2*k) (1/(2*(p:ℝ))) J := by
  sorry

end Nonadditivity.NonadditiveAdmissibility
