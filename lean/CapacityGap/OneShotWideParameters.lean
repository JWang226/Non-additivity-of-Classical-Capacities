import CapacityGap.OneShotParameters
import CapacityGap.QualitativeWideParameters

noncomputable section
namespace Nonadditivity.OneShotParameters

/-- Both positivity conditions needed for the field-code dimension follow
from the manuscript's catalogue parameters. -/
theorem wide_parameters {p : ℕ} [Fact p.Prime] (q : QualitativeParameters.Bounds p)
    (big : 336 ≤ Real.log (p:ℝ)) :
    let W := QIT.log2 ((p:ℝ)/Nat.sqrt p)
    let g := 1/(2*(p:ℝ))
    0 < W ∧ g/2 ≤ q.l*W := by
  intro W g
  have hrate := q.rate
  rw [q.L_eq,q.theta_eq,q.root_eq] at hrate
  have wLarge : 1 ≤ W := by
    change 1 ≤ Real.log ((p:ℝ)/Nat.sqrt p)/Real.log 2
    apply (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
    linarith only [hrate,big,Real.log_two_lt_d9]
  have pp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have gp : g ≤ 1/2 := by
    change 1/(2*(p:ℝ)) ≤ 1/2
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [pp]
  refine ⟨lt_of_lt_of_le zero_lt_one wLarge, ?_⟩
  have retain := mul_le_mul_of_nonneg_left wLarge (by linarith only [q.retention_lo] : 0 ≤ q.l)
  linarith only [retain,q.retention_lo,gp]

end Nonadditivity.OneShotParameters
