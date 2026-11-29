import CapacityGap.MaskCounts
import CapacityGap.PhysicalSprinkling

/-! The entropy left in the completed core is bounded in nats by the same
near-contact deficit that forces the word entropy lower bound. -/
noncomputable section
namespace Nonadditivity.MemoryBudget
open MaskDerivative MaskCounts PhysicalSprinkling Finset
variable {N : ℕ}
local notation "Mask" => Fin N → Bool

theorem mean_le {f g : Mask → ℝ} {l : ℝ} (hl : l∈Set.Icc 0 1) (h : ∀ b, f b≤g b) :
    mean f l ≤ mean g l :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (prod_nonneg fun i _ => by
    cases b i <;> simp [bit,hl.1,sub_nonneg.mpr hl.2])

theorem core_bound (l θ L D δ : ℝ) (hl : l ∈ Set.Icc 0 1) (hL : 0≤L)
    (core : Mask → Finset (Fin N)) (r : ℕ) (extend : ∀ b, sites b⊆core b)
    (size : ∀ b, (core b).card-(sites b).card≤r)
    (S f : Mask → ℝ) (balance : ∀ b, 2*S b ≤ ((core b).card:ℝ)*L-2*f b)
    (contact : (N:ℝ)*(l*θ-D/2-δ)≤mean f l) :
    mean (fun b => 2*S b) l ≤ (N:ℝ)*(l*(L-2*θ)+D+2*δ)+(r:ℝ)*L := by
  have each (b : Mask) : 2*S b ≤ (count b+(r:ℝ))*L-2*f b := by
    have a := size b
    have c := card_le_card (extend b)
    have raw : (core b).card ≤ (sites b).card+r := by omega
    have h : ((core b).card:ℝ) ≤ count b+(r:ℝ) := by rw [count_eq_card]; exact_mod_cast raw
    linarith only [mul_le_mul_of_nonneg_right h hL,balance b]
  have mean' := mean_le hl each
  let w (b : Mask) := ∏ i, bit l (b i)
  have normal : ∑ b, w b=1 := normalized l
  have card : ∑ b, w b*count b=(N:ℝ)*l := first l
  have calc' : mean (fun b : Mask => (count b+(r:ℝ))*L-2*f b) l =
      ((N:ℝ)*l+(r:ℝ))*L-2*mean f l := by
    change (∑ b, w b*((count b+(r:ℝ))*L-2*f b)) = _-2*∑ b,w b*f b
    simp_rw [show ∀ b, w b*((count b+(r:ℝ))*L-2*f b) =
      ((w b*count b)*L+(w b*(r:ℝ))*L)-2*(w b*f b) from by intro b; ring]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,
      ← mul_sum,normal,one_mul,card]
    ring
  rw [calc'] at mean'
  linarith only [mean',contact]

/-- Quantitative incompatibility with room for the finite-mask and test
errors. All information and entropy values use natural logarithms. -/
theorem impossible {I H error Bfrac atom width : ℝ}
    (memory : I≤0.72) (word : 3.65≤H) (e : error≤0.004)
    (regular : Bfrac≤0.008) (a : atom≤0.01) (w : width≤0.01)
    (r0 : 0≤Bfrac) (lower : H/3-atom-Bfrac*(Real.log 2+width)-49*error≤I) : False := by
  have t : Real.log 2≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have max : Bfrac*(Real.log 2+width) ≤ 0.008*1.01 :=
    (mul_le_mul_of_nonneg_left (by linarith : Real.log 2+width≤1.01) r0).trans
      (mul_le_mul_of_nonneg_right regular (by norm_num))
  linarith only [memory,word,e,a,max,lower]

end Nonadditivity.MemoryBudget
