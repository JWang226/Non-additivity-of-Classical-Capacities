import CapacityGap.SMPhysicalSecants
import CapacityGap.SMWideContact
import CapacityGap.CatalogueWideWidths

/-! Finite slope and enlargement estimates under near-saturation, for the
physical mask channel and its actual input, with the same step in both tests. -/
noncomputable section
namespace Nonadditivity.SMPhysicalSecants
open Entropy Contact MaskDerivative PhysicalSprinkling Finset DeterministicCatalogue

theorem wide_mask_secants {p N : ℕ} [Fact p.Prime] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε θ : ℝ} (big : 336 ≤ Q.L) (hθ : 0 < θ) (hθ' : Q.l+2*θ ≤ 0.55)
    (radial : (∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W v).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let h := fun v => mean (deficit P ρ) v / ((N:ℝ)*Real.log 2)
    let W := Real.logb 2 ((p:ℝ)/Q.root)
    let x := ((10^6*Q.L)^4)⁻¹
    let s := sharpShortfall p
    let δ := Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε-h Q.l
    δ ≤ s → W-2*x ≤ deriv h Q.l ∧
      h (Q.l+2*θ)-h (Q.l+θ) ≤ θ*W+11.68*θ^2+s+2*θ*x := by
  intro h W x s δ sat
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0<Q.L := by linarith
  have scale : 0 ≤ ((N:ℝ)*Real.log 2)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have raw : ConvexOn ℝ (Set.Icc 0 1) (mean (deficit P ρ)) :=
    MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have convex : ConvexOn ℝ (Set.Icc 0 1) h := by
    simpa only [smul_eq_mul, h, div_eq_inv_mul] using raw.smul scale
  have pars := QualitativeParameters.wide_channel_parameters Q big
  have hr : 3 ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    rw [Q.L_eq] at big
    linarith only [big,Real.log_le_sub_one_of_pos hp]
  have rp : 0 < Real.sqrt p := by linarith
  have xp : 0 < x := by dsimp [x]; positivity
  have xsmall : x ≤ 0.05 := by
    have a : 10 ≤ 10^6*Q.L := by linarith only [big]
    have ap := pow_le_pow_left₀ (by norm_num : 0≤(10:ℝ)) a 4
    apply (inv_le_iff_one_le_mul₀ (by positivity : 0<(10^6*Q.L)^4)).2
    nlinarith only [ap]
  let η := x/Real.sqrt p
  have hη : 0<η := div_pos xp rp
  have small : η ≤ 0.05 := (div_le_self xp.le (by linarith : 1≤Real.sqrt p)).trans xsmall
  have S := SMFiniteContact.wide_secants h (l:=Q.l) (rate:=W)
    (ceiling:=Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε)
    ⟨pars.1,pars.2.1⟩ hη small hθ hθ' convex
    ((mean_hasDerivAt (deficit P ρ) Q.l).div_const _).differentiableAt
    (fun v range => mask_contact P ρ Q hN (by linarith [range.1]) (by linarith [range.2]) radial)
  change W-2.92*η-δ/η ≤ deriv h Q.l ∧
    h (Q.l+2*θ)-h (Q.l+θ) ≤ θ*W+11.68*θ^2+δ+θ*(2.92*η+δ/η) at S
  have ratio : δ/η ≤ x := by
    apply (div_le_iff₀ hη).2
    apply sat.trans_eq
    dsimp only [s,sharpShortfall,x,η]
    rw [←Q.L_eq]
    simp only [mul_inv,div_eq_mul_inv]
    ring
  have step : 2.92*η ≤ x := by
    change 2.92*(x/Real.sqrt p) ≤ x
    rw [←mul_div_assoc,div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_left hr xp.le,xp]
  refine ⟨by linarith only [S.1,step,ratio],?_⟩
  linarith only [S.2,sat,mul_le_mul_of_nonneg_left (show 2.92*η+δ/η ≤ 2*x by
    linarith only [step,ratio]) hθ.le,mul_assoc θ 2 x,mul_comm θ 2]

end Nonadditivity.SMPhysicalSecants
