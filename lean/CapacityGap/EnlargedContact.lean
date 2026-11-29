import CapacityGap.SprinkledMask

/-! Explicit enlarged-mask secants at finite blocklength. -/
noncomputable section
namespace Nonadditivity.EnlargedContact
open MaskDerivative SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem derivative (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :
    HasDerivAt (sprinkled f core l)
      (mean (fun b => deriv (mean (fun c => f (joinMask (core b) c))) s) l) s := by
  apply HasDerivAt.fun_sum
  intro b _
  exact (mean_hasDerivAt _ s).differentiableAt.hasDerivAt.const_mul _

/-- Eligible means outside both the chosen core and the added set. -/
theorem eligible (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :
    mean (fun b => mean (fun c => ∑ i, if (joinMask (core b) c) i then 0 else
        f (Function.update (joinMask (core b) c) i true) - f (joinMask (core b) c)) s) l =
      (1-s)*deriv (sprinkled f core l) s := by
  let F (b : Mask) (c : Mask) := f (joinMask (core b) c)
  have each (b : Mask) : mean (fun c => ∑ i, if (joinMask (core b) c) i then 0 else
      f (Function.update (joinMask (core b) c) i true)-f (joinMask (core b) c)) s =
      (1-s)*deriv (mean (F b)) s := by
    rw [← eligible_slope]
    congr 1
    funext c
    apply Finset.sum_congr rfl
    intro i _
    by_cases hb : core b i=true
    · cases hc : c i <;> simp [F,join_update,joinMask,hb,hc,
        show Function.update (joinMask (core b) c) i true = joinMask (core b) c from
          (show (joinMask (core b) c) i = true by simp [joinMask,hb]) ▸ Function.update_eq_self i _]
    · cases hc : c i <;> simp [F,join_update,joinMask,Bool.eq_false_iff.mpr hb,hc]
  rw [(derivative f core l s).deriv]
  let w (b : Mask) := ∏ i, bit l (b i)
  change (∑ b, w b*mean _ s) = (1-s)*∑ b, w b*deriv (mean (F b)) s
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [each b]
  ring

/-- A completion cost R and slope loss e discharge both estimates without
a Taylor expansion of the optimized radial envelope. The upper remainder
uses a single tilt at the contact point. -/
theorem secants (a A : ℝ → ℝ) (l t B θ N δ η e R : ℝ)
    (hl : 0<l) (hl1 : l<1) (ht : 0<t) (ht' : 2*t ≤ 1) (_hN : 0≤N)
    (cv : ConvexOn ℝ (Set.Icc 0 1) a) (cvA : ConvexOn ℝ (Set.Icc 0 1) A)
    (da : DifferentiableAt ℝ a l) (dA : DifferentiableAt ℝ A t)
    (near : N*(B-δ) ≤ a l) (slope : N*(θ-e) ≤ deriv a l)
    (lower : a (l+(1-l)*t) ≤ A t) (zero : A 0 ≤ a l+R)
    (upper : A (2*t) ≤ N*(B+η+2*(1-l)*t*θ+(2*(1-l)*t)^2/(l*(1-l)))+R) :
    N*((1-l)*t)*(θ-e)-R ≤ A t-A 0 ∧
      t * deriv A t ≤ N*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+R := by
  have v0 : 0 < (1-l)*t := mul_pos (sub_pos.mpr hl1) ht
  have vL : l < l+(1-l)*t := by linarith
  have v1 : l+(1-l)*t ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hl1.le) (show 0 ≤ 1-t by linarith)]
  have hx := cv.deriv_le_slope ⟨hl.le,hl1.le⟩ ⟨by linarith,v1⟩ vL da
  rw [slope_def_field,add_sub_cancel_left,le_div_iff₀ v0] at hx
  have gain := mul_le_mul_of_nonneg_right slope v0.le
  have first : N*((1-l)*t)*(θ-e) ≤ A t-a l := by nlinarith only [hx,lower,gain]
  have next := cvA.deriv_le_slope ⟨ht.le,by linarith⟩ ⟨by linarith,ht'⟩ (by linarith : t<2*t) dA
  rw [slope_def_field,show 2*t-t=t by ring,le_div_iff₀ ht] at next
  have eq : (2*(1-l)*t)^2/(l*(1-l)) = 4*(1-l)*t^2/l := by
    field_simp [hl.ne', (sub_pos.mpr hl1).ne']
    ring
  rw [eq] at upper
  constructor
  · linarith only [first,zero]
  · nlinarith only [next,first,near,upper]

end Nonadditivity.EnlargedContact
