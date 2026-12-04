import CapacityGap.SMFiniteContact
import CapacityGap.NonadditiveSingleWeight
import CapacityGap.QualitativeParameters

/-! The finite secants of the actual mask-channel profile, from a single Weyl moment. -/
noncomputable section
namespace Nonadditivity.SMPhysicalSecants

open Entropy Contact NonadditiveSingleWeight MaskDerivative PhysicalSprinkling Finset

variable {p N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

omit [Fact p.Prime] in
/-- Evaluating the Bernoulli tilt at the physical retention probability gives
the exact affine term in the contact bound. -/
private theorem contact_identity (Q : QualitativeParameters.Bounds p) {v : ℝ}
    (hv : 0 < v) (hv' : v < 1) :
    binaryKL v Q.u + Real.log (1+Q.k*Q.u^2)/2 =
      v*Q.theta - Real.log (1+Q.k*Q.u^2)/2 + binaryKL v Q.l := by
  have hl : 0 < Q.l := by linarith [Q.retention_lo]
  have hl' : Q.l < 1 := by linarith [Q.retention_hi]
  have hcost : 0 < 1+Q.k*Q.u^2 := by nlinarith [mul_nonneg Q.kpos.le (sq_nonneg Q.u)]
  have ratio : (1-Q.l)/(1-Q.u) = 1/(1+Q.k*Q.u^2) := by
    rw [div_eq_div_iff (sub_pos.mpr Q.u_lt_one).ne' hcost.ne', sub_mul, Q.contact,
      div_mul_cancel₀ _ hcost.ne']
    ring
  have tilt := tilt_kl Q.u_pos Q.u_lt_one hl hl' hv hv'
  rw [ratio, one_div, Real.log_inv,
    show reciprocalTilt Q.u Q.l = 1+Q.k*Q.u by
      rw [Q.contact, reciprocalTilt_contact Q.k Q.u Q.kpos.le Q.u_pos Q.u_lt_one],
    Q.ratio, ← Q.theta_eq] at tilt
  linarith only [tilt]

/-- The moment hypothesis concerns the given input at the sole weight α.
The output states in the conclusion are the actual conditional Kraus outputs.
The parameter ε is the moment overhead in bits per coordinate. -/
theorem mask_contact (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε v : ℝ} (hv : 0 < v) (hv' : v < 1)
    (radial : (∑ w : Fin N → ZMod p, Q.u^(univ.filter (fun i => w i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W w).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let rate := Real.logb 2 ((p:ℝ)/Q.root)
    let ceiling := Q.l*rate - Real.logb 2 (1+Q.k*Q.u^2)/2 + ε
    mean (deficit P ρ) v / ((N:ℝ)*Real.log 2) ≤
      ceiling+(v-Q.l)*rate + binaryKL v Q.l / Real.log 2 := by
  intro rate ceiling
  have ln2 := Real.log_pos one_lt_two
  have size : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have expChange :
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε)) =
        Real.exp ((N:ℝ)*(Real.log (1+Q.k*Q.u^2)/2+ε*Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.logb]
    congr 1
    field_simp
  have bound := radial_upper P ρ Q.k Q.u v (ε*Real.log 2) hv hv' Q.u_pos Q.u_lt_one
    (radial.trans_eq expChange)
  rw [contact_identity Q hv hv'] at bound
  rw [div_le_iff₀ (mul_pos size ln2)]
  dsimp only [ceiling, rate, Real.logb]
  rw [← Q.theta_eq]
  convert bound using 1
  field_simp
  ring

/-- Both finite secants in bits for the same mask input. Convexity,
differentiability, and contact all follow from the physical model. -/
theorem mask_secants (P : System p N d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hN : 0 < N) {ε η θ : ℝ} (hη : 0 < η) (hη' : η ≤ 0.09)
    (hθ : 0 < θ) (hθ' : Q.l+2*θ ≤ 0.6)
    (radial : (∑ w : Fin N → ZMod p, Q.u^(univ.filter (fun i => w i ≠ 0)).card *
      Complex.normSq (ρ.matrix*P.W w).trace) ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let h := fun v => mean (deficit P ρ) v / ((N:ℝ)*Real.log 2)
    let rate := Real.logb 2 ((p:ℝ)/Q.root)
    let δ := Q.l*rate - Real.logb 2 (1+Q.k*Q.u^2)/2 + ε - h Q.l
    rate-(25/8)*η-δ/η ≤ deriv h Q.l ∧
      h (Q.l+2*θ)-h (Q.l+θ) ≤ θ*rate+(25/2)*θ^2+δ+θ*((25/8)*η+δ/η) := by
  intro h rate δ
  have scale : 0 ≤ ((N:ℝ)*Real.log 2)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have raw : ConvexOn ℝ (Set.Icc 0 1) (mean (deficit P ρ)) :=
    MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have convex : ConvexOn ℝ (Set.Icc 0 1) h := by
    simpa only [smul_eq_mul, h, div_eq_inv_mul] using raw.smul scale
  have half : 1/2 ≤ Q.l := by
    rw [Q.l_eq, Q.root_eq]
    exact SMContactRates.retention_half (Fact.out : p.Prime).one_lt
  apply SMFiniteContact.secants h ⟨half, Q.retention_hi⟩ hη hη' hθ hθ' convex
    ((mean_hasDerivAt (deficit P ρ) Q.l).div_const _).differentiableAt
  intro v range
  exact mask_contact P ρ Q hN (by linarith [range.1]) (by linarith [range.2]) radial

end Nonadditivity.SMPhysicalSecants
