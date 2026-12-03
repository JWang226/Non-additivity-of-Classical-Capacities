import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

/-! Finite contact estimates for Lemmas S7 and S9. -/
namespace Nonadditivity.SMContactRates

/-- With the manuscript's interval size, the retention probability is at least one half. -/
theorem retention_half {p : ℕ} (hp : 1 < p) :
    let k : ℝ := Nat.sqrt p
    1/2 ≤ (p-k)/(p+k^2-2*k) := by
  intro k
  have primeSize : (1:ℝ) < p := by exact_mod_cast hp
  have square : k^2 ≤ p := by dsimp only [k]; exact_mod_cast Nat.sqrt_le' p
  have denominator : 0 < (p:ℝ)+k^2-2*k := by nlinarith only [primeSize, sq_nonneg (k-1)]
  apply (le_div_iff₀ denominator).mpr
  linarith only [square]

/-- Both secant arguments choose the larger of the inverse dimension and
the square root of the contact deficit. This also handles zero deficit. -/
private theorem step_bounds {m : ℕ} {δ : ℝ} (hm : 0 < m) (hd : 0 ≤ δ) :
    let x := max (Real.sqrt δ) (m:ℝ)⁻¹
    0 < x ∧ x ≤ Real.sqrt δ + (m:ℝ)⁻¹ ∧ δ / x ≤ Real.sqrt δ := by
  intro x
  have pos : 0 < x := (inv_pos.mpr (Nat.cast_pos.mpr hm)).trans_le (le_max_right _ _)
  refine ⟨pos, max_le (le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg m)))
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)), (div_le_iff₀ pos).mpr ?_⟩
  calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hd).symm
       _ ≤ Real.sqrt δ * x := mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)

/-- Quantitative derivative loss from the one-sided secant inequality in S7. -/
theorem secant_loss {m : ℕ} {δ slope rate : ℝ} (hm : 12 ≤ m)
    (hd : 0 ≤ δ) (hsmall : δ ≤ 0.0081)
    (secant : ∀ x : ℝ, 0 < x → x ≤ 0.09 → rate - (25/8)*x - δ/x ≤ slope) :
    rate - (33/8)*(Real.sqrt δ + (m:ℝ)⁻¹) ≤ slope := by
  let x := max (Real.sqrt δ) (m:ℝ)⁻¹
  obtain ⟨pos, up, ratio⟩ := step_bounds (by omega : 0 < m) hd
  have size : x ≤ 0.09 := by
    apply max_le
    · nlinarith only [Real.sq_sqrt hd, hsmall, Real.sqrt_nonneg δ]
    · rw [← one_div, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m))]
      have : (12:ℝ) ≤ m := by exact_mod_cast hm
      linarith
  linarith only [secant x pos size, up, ratio, Real.sqrt_nonneg δ,
    inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)]

/-- The right secant in S7, keeping the finite contact deficit and slope loss. -/
theorem enlarged_secant {h : ℝ → ℝ} {l θ rate ceiling δ loss slope : ℝ}
    (hθ : 0 ≤ θ) (atContact : h l = ceiling-δ)
    (upper : h (l+2*θ) ≤ ceiling + 2*θ*rate + (25/8)*(2*θ)^2)
    (support : h l+θ*slope ≤ h (l+θ)) (derivative : rate-loss ≤ slope) :
    h (l+2*θ)-h (l+θ) ≤ θ*rate+(25/2)*θ^2+δ+θ*loss := by
  nlinarith only [upper, support, atContact, mul_le_mul_of_nonneg_left derivative hθ]

/-- Local lower Taylor estimate for the stationary tilt. Here λ is the
original density, μ the enlarged density, and k/p the tilt at λ. -/
theorem stationary_taylor {p k l η g : ℝ} (hp : 0 < p) (hk : 0 ≤ k)
    (hl : 0 < l) (hl' : l ≤ 1) (hη : 0 < η) (hs : η ≤ 1/2)
    (hg : 0 ≤ g) (hg' : g ≤ p) :
    let μ := l+(1-l)*η
    let c := (k/p)*(l/μ)*(1-η)
    η*(k*g/p-1) - (2+k*((1-l)/l+k))*η^2 ≤
      Real.log 2 * (Real.logb 2 (1-η) + g/p*Real.logb 2 ((1-η+η*p*c)/(1-η))) := by
  intro μ c
  let a := (1-l)/l
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl') hl.le
  have hm : 0 < μ := add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hl') hη.le)
  have he : 0 < 1-η := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos he
  have first : -η-2*η^2 ≤ Real.log (1-η) := by
    apply le_trans _ hlog
    rw [le_sub_iff_add_le, ← one_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ he]
    nlinarith only [mul_nonneg (sq_nonneg η) (show 0 ≤ 1-2*η by linarith)]
  let y := η*k*l/μ
  have hy : 0 ≤ y := div_nonneg (by positivity) hm.le
  have identity : (1-η+η*p*c)/(1-η) = 1+y := by
    dsimp only [c,y]; field_simp [hp.ne',hm.ne',he.ne']
  have hden : 0 < 1 + (a+k)*η := by positivity
  have invBound : 1-(1+y)⁻¹ = η*k/(1+(a+k)*η) := by
    have hy1 : 0 < 1+y := by positivity
    field_simp [hy1.ne', hden.ne']
    dsimp only [y,a]
    field_simp [hl.ne',hm.ne']
    dsimp only [μ]
    ring
  have second : η*k-(k*(a+k))*η^2 ≤ Real.log (1+y) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [invBound,le_div_iff₀ hden]
    nlinarith only [mul_nonneg (mul_nonneg hk (sq_nonneg (a+k))) (pow_nonneg hη.le 3)]
  have frac : 0 ≤ g/p := div_nonneg hg hp.le
  have frac' : g/p ≤ 1 := (div_le_one hp).mpr hg'
  have loss := mul_le_of_le_one_left (mul_nonneg (mul_nonneg hk (add_nonneg ha hk)) (sq_nonneg η)) frac'
  rw [identity]
  have log_conversion : Real.log 2 * (Real.logb 2 (1-η) + g/p*Real.logb 2 (1+y)) =
      Real.log (1-η) + g/p*Real.log (1+y) := by
    unfold Real.logb
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  rw [log_conversion]
  change η*(k*g/p-1) - (2+k*(a+k))*η^2 ≤ _
  have scaled := mul_le_mul_of_nonneg_left second frac
  linear_combination first + scaled + loss

/-- Dividing the averaged Taylor inequality by the chosen positive width gives
the collision gain rate in S9, uniformly at zero or positive deficit. -/
theorem collision_loss {m : ℕ} {δ C gain ηp : ℝ} (hm : 0 < m) (hd : 0 ≤ δ)
    (hC : 0 ≤ C) (hsmall : max (Real.sqrt δ) (m:ℝ)⁻¹ ≤ ηp)
    (bound : ∀ η : ℝ, 0 < η → η ≤ ηp → η*gain ≤ Real.log 2*δ + C*η^2) :
    gain ≤ (Real.log 2+C)*(Real.sqrt δ+(m:ℝ)⁻¹) := by
  let x := max (Real.sqrt δ) (m:ℝ)⁻¹
  obtain ⟨pos, up, ratio⟩ := step_bounds hm hd
  have h : gain ≤ (Real.log 2*δ+C*x^2)/x := (le_div_iff₀ pos).mpr (by
    rw [mul_comm gain x]; exact bound x pos hsmall)
  have divEq : (Real.log 2*δ+C*x^2)/x = Real.log 2*(δ/x)+C*x := by
    field_simp [pos.ne']
  rw [divEq] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left ratio (Real.log_pos (by norm_num : (1:ℝ)<2)).le,
    mul_le_mul_of_nonneg_left up hC, mul_nonneg (Real.log_pos (by norm_num : (1:ℝ)<2)).le
      (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m))]

end Nonadditivity.SMContactRates
