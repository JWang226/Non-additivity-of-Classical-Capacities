import CapacityGap.MaskContact
import CapacityGap.MaskConvexity
import CapacityGap.MaskIncrement

/-! At Bell contact, a near-extremizing physical input must retain a large
mean Umegaki increment over its missing sites. Only the radial moment at
a single tilt is used, independently of the number of uses. -/
noncomputable section
namespace Nonadditivity.ContactIncrement
open Entropy Channels MaskDerivative Contact
open scoped Matrix

theorem missing_divergence {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (ρ : DensityMatrix d) (k u l z η δ : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1)
    (hl : l = u*(1+k*u)/(1+k*u^2)) (hz : 0 < z) (hzl : z < l) (hl1 : l < 1)
    (radial : (∑ v, u^(Finset.univ.filter (fun i => v i ≠ 0)).card * Complex.normSq
      (ρ.matrix * W v).trace) ≤ Real.exp ((m:ℝ) * (Real.log (1+k*u^2)/2+η)))
    (near : (m:ℝ) * (binaryKL l u + Real.log (1+k*u^2)/2-δ) ≤
      mean (fun b => Real.log (Fintype.card d)-((MaskAction.conditionalChannel b U).output ρ).vonNeumann) l) :
    let s := fun b => (MaskAction.conditionalChannel b U).output ρ
    (1-l)*(m:ℝ)*(Real.log (1+k*u) - ((δ+η)/z + z/(l*(1-l)))) ≤
      mean (fun b => ∑ i, if b i then 0 else Affinity.relativeEntropy (s (Function.update b i true)) (s b)) l := by
  let s := fun b => (MaskAction.conditionalChannel b U).output ρ
  let f := fun b => Real.log (Fintype.card d)-(s b).vonNeumann
  have ieq (b : Fin m → Bool) (i : Fin m) (hi : b i = false) :
      Affinity.relativeEntropy (s (Function.update b i true)) (s b) = f (Function.update b i true)-f b := by
    have h := MaskIncrement.adjacent_entropy U W hcard horth hconj hmul b i ρ
    change Affinity.relativeEntropy (s (Function.update b i true)) (s (Function.update b i false)) =
      (s (Function.update b i false)).vonNeumann - _ at h
    rw [← hi,Function.update_eq_self] at h
    dsimp only [f]
    linarith only [h]
  have form : (fun b => ∑ i, if b i then 0 else Affinity.relativeEntropy (s (Function.update b i true)) (s b)) =
      fun b => ∑ i, if b i then 0 else f (Function.update b i true)-f b := by
    funext b
    apply Finset.sum_congr rfl
    intro i _
    cases hb : b i <;> simp [hb, ieq]
  change _ ≤ mean (fun b => ∑ i, if b i then 0 else Affinity.relativeEntropy (s (Function.update b i true)) (s b)) l
  rw [form, eligible_slope, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hl1.le)
  have hl0 : 0 < l := hz.trans hzl
  have hv : 0 < l-z := sub_pos.mpr hzl
  have hv1 : l-z < 1 := by linarith
  let support (v : Fin m → ZMod p) := Finset.univ.filter fun i => v i ≠ 0
  have mask (b) (v) : ((s b).matrix * W v).trace = if ∀ i ∈ support v, b i = true then (ρ.matrix * W v).trace else 0 := by
    simpa [s,support] using MaskAction.conditional_coefficient U W hconj b ρ.matrix v
  have left := MaskedPurity.entropyFromMaskedCoefficients W hcard horth ρ s support
    mask hv hv1 hu hu' radial
  change mean f (l-z) ≤ (m:ℝ)*binaryKL (l-z) u + (m:ℝ)*(Real.log (1+k*u^2)/2+η) at left
  have cv := MaskConvexity.deficit_convex U W hcard horth hconj hmul ρ
  change ConvexOn ℝ (Set.Icc 0 1) (mean f) at cv
  have der := cv.slope_le_deriv (x := l-z) (y := l) ⟨hv.le,hv1.le⟩ ⟨hl0.le,hl1.le⟩
    (by linarith) (mean_hasDerivAt f l).differentiableAt
  rw [slope_def_field,show l-(l-z)=z by ring,div_le_iff₀ hz] at der
  have compare := MaskContact.fixed_tilt_tangent k u hk hu hu'
  change ∀ v : ℝ, 0 < v → v < 1 → binaryKL v u - binaryKL (u*(1+k*u)/(1+k*u^2)) u ≤ _ at compare
  rw [← hl] at compare
  have tang := mul_le_mul_of_nonneg_left (compare (l-z) hv hv1) (Nat.cast_nonneg m : (0:ℝ) ≤ _)
  change (m:ℝ)*_ ≤ mean f l at near
  apply (mul_le_mul_iff_of_pos_right hz).mp
  have algebra : ((m:ℝ)*(Real.log (1+k*u)-((δ+η)/z+z/(l*(1-l)))))*z =
      (m:ℝ)*(z*Real.log (1+k*u)-(δ+η)-z^2/(l*(1-l))) := by
    field_simp [hz.ne',hl0.ne',(sub_pos.mpr hl1).ne']; ring
  rw [algebra]
  ring_nf at tang ⊢
  linarith only [der, left, near, tang]

end Nonadditivity.ContactIncrement
