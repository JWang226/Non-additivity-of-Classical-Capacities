import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

namespace Nonadditivity.SMContactRates

theorem retention_half {p : ℕ} (hp : 1 < p) :
    let k : ℝ := Nat.sqrt p
    1/2 ≤ (p-k)/(p+k^2-2*k) := by
  sorry

theorem secant_loss {m : ℕ} {δ slope rate : ℝ} (hm : 12 ≤ m)
    (hd : 0 ≤ δ) (hsmall : δ ≤ 0.0081)
    (secant : ∀ x : ℝ, 0 < x → x ≤ 0.09 → rate - (25/8)*x - δ/x ≤ slope) :
    rate - (33/8)*(Real.sqrt δ + (m:ℝ)⁻¹) ≤ slope := by
  sorry

theorem enlarged_secant {h : ℝ → ℝ} {l θ rate ceiling δ loss slope : ℝ}
    (hθ : 0 ≤ θ) (atContact : h l = ceiling-δ)
    (upper : h (l+2*θ) ≤ ceiling + 2*θ*rate + (25/8)*(2*θ)^2)
    (support : h l+θ*slope ≤ h (l+θ)) (derivative : rate-loss ≤ slope) :
    h (l+2*θ)-h (l+θ) ≤ θ*rate+(25/2)*θ^2+δ+θ*loss := by
  sorry

theorem stationary_taylor {p k l η g : ℝ} (hp : 0 < p) (hk : 0 ≤ k)
    (hl : 0 < l) (hl' : l ≤ 1) (hη : 0 < η) (hs : η ≤ 1/2)
    (hg : 0 ≤ g) (hg' : g ≤ p) :
    let μ := l+(1-l)*η
    let c := (k/p)*(l/μ)*(1-η)
    η*(k*g/p-1) - (2+k*((1-l)/l+k))*η^2 ≤
      Real.log 2 * (Real.logb 2 (1-η) + g/p*Real.logb 2 ((1-η+η*p*c)/(1-η))) := by
  sorry

theorem collision_loss {m : ℕ} {δ C gain ηp : ℝ} (hm : 0 < m) (hd : 0 ≤ δ)
    (hC : 0 ≤ C) (hsmall : max (Real.sqrt δ) (m:ℝ)⁻¹ ≤ ηp)
    (bound : ∀ η : ℝ, 0 < η → η ≤ ηp → η*gain ≤ Real.log 2*δ + C*η^2) :
    gain ≤ (Real.log 2+C)*(Real.sqrt δ+(m:ℝ)⁻¹) := by
  sorry

end Nonadditivity.SMContactRates
