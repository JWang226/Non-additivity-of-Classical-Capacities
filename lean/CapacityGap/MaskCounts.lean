import CapacityGap.MaskDerivative

/-! Binomial variance and a tail bound for regular coordinate masks.
The dimension of a single channel use is the only scale in the estimate. -/
noncomputable section
namespace Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def indicator (i : Fin m) (b : Mask) : ℝ := if b i then 1 else 0
def count (b : Mask) : ℝ := ∑ i, indicator i b

theorem count_eq_card (b : Mask) : count b = (univ.filter (fun i => b i=true)).card := by
  simp [count,indicator]

theorem one (v : ℝ) (i : Fin m) : mean (indicator i) v = v := by
  simpa [mean,bit,indicator] using Tilt.supportSurvival v ({i}:Finset (Fin m))

theorem two (v : ℝ) (i j : Fin m) (h : i ≠ j) :
    mean (fun b => indicator i b*indicator j b) v = v^2 := by
  have q := Tilt.supportSurvival v ({i,j}:Finset (Fin m))
  rw [Finset.card_pair h] at q
  rw [← q]
  apply sum_congr rfl
  intro b _
  cases hi : b i <;> cases hj : b j <;> simp [indicator,hi,hj,bit]

theorem normalized (v : ℝ) : (∑ b : Mask, ∏ i, bit v (b i)) = 1 := by
  simpa [bit] using Tilt.supportSurvival v (∅:Finset (Fin m))

theorem first (v : ℝ) : mean (count (m:=m)) v = m*v := by
  simp only [mean,count,Finset.mul_sum]
  rw [sum_comm]
  change (∑ i : Fin m, mean (indicator i) v) = _
  simp [one]

theorem variance (v : ℝ) : mean (fun b : Mask => (count b-(m:ℝ)*v)^2) v = m*v*(1-v) := by
  have centered (b : Mask) : count b-(m:ℝ)*v = ∑ i, (indicator i b-v) := by
    simp [count,sum_sub_distrib]
  have cross (i j : Fin m) : mean (fun b => (indicator i b-v)*(indicator j b-v)) v =
      if i=j then v*(1-v) else 0 := by
    have expand (b : Mask) : (indicator i b-v)*(indicator j b-v) =
        indicator i b*indicator j b-indicator i b*v-indicator j b*v+v^2 := by ring
    simp only [mean,expand,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← mul_assoc,← Finset.sum_mul,normalized,one_mul]
    have a := one v i
    have c := one v j
    unfold mean at a c
    by_cases eq : i=j
    · subst j
      have idem (b : Mask) : (∏ t,bit v (b t))*indicator i b*indicator i b =
          (∏ t,bit v (b t))*indicator i b := by cases hi : b i <;> simp [indicator,hi]
      simp only [idem,a,if_true]; ring
    · have pair := two v i j eq
      unfold mean at pair
      simp only [← mul_assoc] at pair
      rw [if_neg eq,pair,a,c]
      ring
  have expand (b : Mask) : (count b-(m:ℝ)*v)^2 =
      ∑ i, ∑ j, (indicator i b-v)*(indicator j b-v) := by
    rw [centered,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  unfold mean
  simp only [expand,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f := fun b j =>
    (∏ i,bit v (b i))*((indicator _ b-v)*(indicator j b-v)))]
  change (∑ i : Fin m, ∑ j, mean (fun b => (indicator i b-v)*(indicator j b-v)) v) = _
  simp [cross,mul_assoc]

theorem tail {v a : ℝ} (hv : v∈Set.Icc 0 1) (ha : 0<a) :
    a^2 * mean (fun b : Mask => if a ≤ |count b-(m:ℝ)*v| then 1 else 0) v ≤ m*v*(1-v) := by
  rw [← variance v]
  unfold mean
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b _
  have w : 0 ≤ ∏ i, bit v (b i) := prod_nonneg fun i _ => by
    cases b i <;> simp [bit,hv.1,sub_nonneg.mpr hv.2]
  dsimp only
  by_cases large : a ≤ |count b-(m:ℝ)*v|
  · rw [if_pos large,mul_one,mul_comm]
    apply mul_le_mul_of_nonneg_left _ w
    have pow := pow_le_pow_left₀ ha.le large 2
    simpa using pow
  · simp [large,mul_nonneg w (sq_nonneg _)]

end Nonadditivity.MaskCounts
