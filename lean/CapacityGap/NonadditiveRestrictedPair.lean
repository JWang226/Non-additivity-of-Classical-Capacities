import CapacityGap.NonadditiveFixedForm
import CapacityGap.NonadditiveRestrictionRates

/-! The channel estimates for a specified principal subform of one good
chart. The ambient and actual coordinate counts enter the bounds separately. -/

noncomputable section
namespace Nonadditivity.Dilation
open Channels RegularizedHolevo ActualConsequences CoreTensor LocalChart QualitativeParameters
open scoped Matrix

theorem restricted_form_rates {p m g : ℕ} [Fact p.Prime] (hm : Even m)
    (A : Chart p g) (e : Fin m ↪o Fin (2*g^2))
    (regular : LinearMap.ker (NonadditiveRestriction.form A e) = ⊥)
    (q : Bounds p) (ε τ : ℝ) (short : A.shortfall q.l (maskCeiling q) ε)
    (mask_pad : ((2*g^2 : ℕ) : ℝ)*(maskCeiling q-ε) ≤ (m : ℝ)*(maskCeiling q-τ))
    (dil_pad : ((2*g^2 : ℕ) : ℝ)*(dilationCeiling q + UniformRadial.slack p g) ≤
      (m : ℝ)*(dilationCeiling q + (m : ℝ)^(-(1/8 : ℝ))))
    (small : (m : ℝ)^(-(1/8 : ℝ)) ≤ τ/2) :
    FormRates p m τ (NonadditiveForm.restrict e A.J) := by
  let J := NonadditiveForm.restrict e A.J
  let B := NonadditiveRestriction.form A e
  let d := Fin (p^(m/2))
  have ha : B.IsAlt := ChartCore.matrix_isAlt J A.two_ne_zero
  have hn : B.Nondegenerate := ha.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun x hx => LinearMap.ker_eq_bot'.mp regular x (LinearMap.ext hx))
  let X := Classical.choice (finite_representation J A.two_ne_zero regular)
  have hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d := word_card p m hm
  apply form_rates_of_shortfall J A.two_ne_zero hn X hm q τ _ _ small
  · intro n ρ
    have h := NonadditiveRestriction.mask_deficit A e hn X hd q.l (maskCeiling q) ε short n ρ
    rw [Nat.cast_mul, mul_assoc] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_left mask_pad (Nat.cast_nonneg _))
  · intro n ρ
    have h := NonadditiveRestriction.weighted_moment A e hn X hd n q.u q.u_pos.le q.u_lt_one.le ρ
    apply h.trans (Real.exp_le_exp.mpr ?_)
    simp only [dilationCeiling, q.k_eq] at dil_pad ⊢
    simpa only [Nat.cast_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left dil_pad (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ ↑(n+1 : ℕ))

end Nonadditivity.Dilation
