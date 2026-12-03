import CapacityGap.LocalTests

/-! A change of Bernoulli measure keeps the Weyl-coefficient estimate at the
single density used to define admissibility, even when the mask is enlarged. -/

noncomputable section
namespace Nonadditivity.NonadditiveSingleWeight

open Channels Collision Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

/-- Reciprocal of the Bernoulli change-of-measure tilt. -/
def reciprocalTilt (u v : ℝ) : ℝ := v * (1-u) / (u*(1-v))

theorem reciprocalTilt_pos {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) : 0 < reciprocalTilt u v :=
  div_pos (mul_pos hv (sub_pos.mpr hu1)) (mul_pos hu (sub_pos.mpr hv1))

theorem reciprocalTilt_one_le {u v : ℝ} (hu : 0 < u) (hv1 : v < 1)
    (huv : u ≤ v) : 1 ≤ reciprocalTilt u v := by
  rw [reciprocalTilt, le_div_iff₀ (mul_pos hu (sub_pos.mpr hv1))]
  linarith

theorem reciprocalTilt_contact (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) :
    reciprocalTilt u (u*(1+k*u)/(1+k*u^2)) = 1+k*u := by
  have hH : 0 < 1+k*u^2 := by positivity
  have hc : 1-u*(1+k*u)/(1+k*u^2) = (1-u)/(1+k*u^2) := by field_simp; ring
  rw [reciprocalTilt,hc]
  field_simp [hu.ne', (sub_pos.mpr hu1).ne',hH.ne']

section Purity
variable {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
  (hcard : Fintype.card L = Fintype.card d ^ 2)
  (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
  (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
  (supp : L → Finset (Fin m))
  (hmask : ∀ t j, ((σ t).matrix * W j).trace =
    if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)

include hcard horth hmask

/-- Exact tilted purity at any new mask density in terms of the original
single Weyl moment. No bound at a neighbouring Weyl weight enters. -/
theorem exact_purity {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) :
    (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))) =
    ((1-v)/(1-u))^m * ∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace := by
  have hK := reciprocalTilt_pos hu hu1 hv hv1
  have hdiv : v/reciprocalTilt u v = u*(1-v)/(1-u) := by
    dsimp [reciprocalTilt]
    field_simp [hv.ne',hu.ne',(sub_pos.mpr hu1).ne',(sub_pos.mpr hv1).ne']
  have hx : 1-v+v/reciprocalTilt u v = (1-v)/(1-u) := by
    rw [hdiv]
    field_simp [(sub_pos.mpr hu1).ne']
    ring
  have hw : (v/reciprocalTilt u v)/((1-v)/(1-u)) = u := by
    rw [hdiv]
    field_simp [(sub_pos.mpr hu1).ne',(sub_pos.mpr hv1).ne']
  simpa only [hx,hw] using
    exact_tilted_purity W hcard horth ρ σ supp hmask hv.le hv1 hK

/-- Logarithmic form of the exact identity with an upper bound on the
Weyl moment at the sole prescribed weight. -/
theorem log_purity_upper {u v B : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1)
    (hrad : (∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*B)) :
    Real.log (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))) ≤
    (m:ℝ)*(Real.log ((1-v)/(1-u)) + B) := by
  let F := ∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity))
  have hK := reciprocalTilt_pos hu hu1 hv hv1
  have term (t : Fin m → Bool) : 0 < Tilt.maskMass v t *
      ((reciprocalTilt u v)⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity)) := by
    have hmass : 0 < Tilt.maskMass v t := Finset.prod_pos fun i _ => by
      cases t i <;> simp [hv,hv1]
    exact mul_pos hmass (mul_pos (pow_pos (inv_pos.mpr hK) _)
      (mul_pos (by exact_mod_cast Fintype.card_pos) (σ t).purity_pos))
  have hF : 0 < F := Finset.sum_pos (fun t _ => term t) Finset.univ_nonempty
  have hratio := div_pos (sub_pos.mpr hv1) (sub_pos.mpr hu1)
  change Real.log F ≤ _
  have upper : F ≤ ((1-v)/(1-u))^m * Real.exp ((m:ℝ)*B) :=
    (exact_purity W hcard horth ρ σ supp hmask hu hu1 hv hv1).le.trans
      (mul_le_mul_of_nonneg_left hrad (pow_nonneg hratio.le _))
  have h := Real.log_le_log hF upper
  rw [Real.log_mul (pow_pos hratio _).ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at h
  linarith only [h]
end Purity

/-- Exact loss of the Bernoulli tilt away from the contact density. -/
theorem tilt_kl {u v l : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv1 : v < 1) (hl : 0 < l) (hl1 : l < 1) :
    Real.log ((1-v)/(1-u)) + l*Real.log (reciprocalTilt u v) =
    Contact.binaryKL l u - Contact.binaryKL l v := by
  have hu' := sub_pos.mpr hu1
  have hv' := sub_pos.mpr hv1
  have hl' := sub_pos.mpr hl1
  simp only [reciprocalTilt,Contact.binaryKL,Real.log_div hv'.ne' hu'.ne',
    Real.log_div (mul_pos hv hu').ne' (mul_pos hu hv').ne',
    Real.log_mul hv.ne' hu'.ne',Real.log_mul hu.ne' hv'.ne',
    Real.log_div hl.ne' hu.ne',Real.log_div hl.ne' hv.ne',
    Real.log_div hl'.ne' hu'.ne',Real.log_div hl'.ne' hv'.ne']
  ring

theorem binaryKL_nonneg {l v : ℝ} (hl : 0 < l) (hl1 : l < 1)
    (hv : 0 < v) (hv1 : v < 1) : 0 ≤ Contact.binaryKL l v := by
  have hc := sub_pos.mpr hl1
  have hd := sub_pos.mpr hv1
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hl)) hl.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hd hc)) hc.le
  have eq : l*(v/l-1)+(1-l)*((1-v)/(1-l)-1) = 0 := by
    field_simp [hl.ne',hc.ne']
    ring
  simp only [Contact.binaryKL,Real.log_div hl.ne' hv.ne',Real.log_div hc.ne' hd.ne']
  rw [Real.log_div hv.ne' hl.ne'] at h₁
  rw [Real.log_div hd.ne' hc.ne'] at h₂
  linarith only [h₁,h₂,eq]

section Purity
variable {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
  (hcard : Fintype.card L = Fintype.card d ^ 2)
  (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
  (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
  (supp : L → Finset (Fin m))
  (hmask : ∀ t j, ((σ t).matrix * W j).trace =
    if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)

include hcard horth hmask


/-- The manuscript's stationary-tilt bound, including the exact penalty
away from the original mask density. This applies at the contact point as
well as on either side, and the radial hypothesis is only at u. -/
theorem stationary_purity (hm : 0 < m) {u v k K l η : ℝ} (hk : 0 ≤ k)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hK : K = 1+k*u) (hl : l = u*K/(1+k*u^2))
    (hrad : (∑ j, u^(supp j).card * Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*(η+Real.log (1+k*u^2)/2))) :
    Real.log (∑ t, Tilt.maskMass v t * ((reciprocalTilt u v)⁻¹^(trueSites t).card *
      ((Fintype.card d:ℝ)*(σ t).purity)))/(m:ℝ) + l*Real.log (reciprocalTilt u v) ≤
      l*Real.log K - Real.log (1+k*u^2)/2 - Contact.binaryKL l v + η := by
  have hH : 0 < 1+k*u^2 := by positivity
  have hlpos : 0 < l := by rw [hl,hK]; positivity
  have hl1 : l < 1 := by
    rw [hl,hK,div_lt_one hH]
    linarith only [hu1]
  have upper := log_purity_upper W hcard horth ρ σ supp hmask hu hu1 hv hv1 hrad
  have scaled := (div_le_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ)<m)).2
    (upper.trans_eq (mul_comm _ _))
  have kl := tilt_kl hu hu1 hv hv1 hlpos hl1
  have contact := Contact.bellContact k u hk hu hu1
  dsimp only at contact
  rw [←hK,←hl] at contact
  linarith only [scaled,kl,contact]

end Purity

end Nonadditivity.NonadditiveSingleWeight
