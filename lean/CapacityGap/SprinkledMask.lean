import CapacityGap.MaskDerivative
import CapacityGap.MaskContact

/-! Two independent mask draws with a core completed after the first draw.
Both the near-contact gain and the enlarged singleton cost retain uniform
finite bounds in the number of original tensor coordinates. -/
noncomputable section
namespace Nonadditivity.SprinkledMask
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def joinMask (b c : Mask) : Mask := fun i => b i || c i

theorem join_update (b c : Mask) (i : Fin m) (v : Bool) :
    joinMask b (Function.update c i v) = Function.update (joinMask b c) i (b i || v) := by
  funext j
  by_cases h : j=i
  · subst j; simp [joinMask]
  · simp [joinMask,h,Function.update_of_ne]

theorem anchor_increment (f : Mask → ℝ) (b c : Mask) (i : Fin m) :
    increment (fun z => f (joinMask b z)) i c =
      if b i then 0 else increment f i (joinMask b c) := by
  unfold increment
  simp only [join_update]
  cases h : b i <;> simp

theorem anchor_convex (f : Mask → ℝ) (h : ∀ i j c, i ≠ j → 0 ≤ increment (increment f i) j c)
    (b : Mask) : ConvexOn ℝ (Set.Icc 0 1) (mean (fun c => f (joinMask b c))) := by
  apply mean_convex
  intro i j c hij
  change 0 ≤ increment (fun z => increment (fun a => f (joinMask b a)) i z) j c
  simp_rw [anchor_increment]
  cases b i <;> simp only [Bool.false_eq_true,if_false,if_true]
  · rw [anchor_increment]
    cases hj : b j <;> simp [h i j _ hij]
  · simp [increment]

def sprinkled (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :=
  mean (fun b => mean (fun c => f (joinMask (core b) c)) s) l

private theorem mass_nonneg {v : ℝ} (hv : v∈Set.Icc 0 1) (b : Mask) :
    0 ≤ ∏ i, bit v (b i) := prod_nonneg fun i _ => by cases b i <;> simp [bit,hv.1,sub_nonneg.mpr hv.2]

private theorem mass_sum (v : ℝ) : (∑ b : Mask, ∏ i, bit v (b i))=1 := by
  simpa [bit] using Tilt.supportSurvival v (∅ : Finset (Fin m))

theorem convex (f : Mask → ℝ) (core : Mask → Mask) (l : ℝ) (hl : l∈Set.Icc 0 1)
    (h : ∀ i j c, i≠j → 0 ≤ increment (increment f i) j c) :
    ConvexOn ℝ (Set.Icc 0 1) (sprinkled f core l) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  let F (c : Mask) (s : ℝ) := mean (fun z => f (joinMask (core c) z)) s
  let w (c : Mask) := ∏ i, bit l (c i)
  change (∑ c, w c*F c (a*x+b*y)) ≤ a*(∑ c, w c*F c x)+b*(∑ c, w c*F c y)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  have point : F c (a*x+b*y) ≤ a*F c x+b*F c y := (anchor_convex f h (core c)).2 hx hy ha hb hab
  calc
    _ ≤ w c*(a*F c x+b*F c y) := mul_le_mul_of_nonneg_left point (mass_nonneg hl c)
    _ = _ := by ring

/-- Adding the completion before sprinkling perturbs the original product
law by at most its pointwise entropy cost. -/
theorem coupling (f : Mask → ℝ) (core : Mask → Mask) (l s R : ℝ) (hl : l∈Set.Icc 0 1)
    (hs : s∈Set.Icc 0 1) (h : ∀ b c, 0 ≤ f (joinMask (core b) c)-f (joinMask b c) ∧
      f (joinMask (core b) c)-f (joinMask b c) ≤ R) :
    let gap := sprinkled f core l s-mean f (l+(1-l)*s)
    0 ≤ gap ∧ gap ≤ R := by
  have inner (b : Mask) : 0 ≤ mean (fun c => f (joinMask (core b) c)) s -
      mean (fun c => f (joinMask b c)) s ∧
      mean (fun c => f (joinMask (core b) c)) s - mean (fun c => f (joinMask b c)) s ≤ R := by
    simp only [mean,← Finset.sum_sub_distrib,← mul_sub]
    refine ⟨sum_nonneg (fun c _ => mul_nonneg (mass_nonneg hs c) (h b c).1),?_⟩
    have up := sum_le_sum (s:=univ) fun c _ => mul_le_mul_of_nonneg_left (h b c).2 (mass_nonneg hs c)
    rwa [← sum_mul,mass_sum,one_mul] at up
  dsimp only
  rw [← mean_union]
  let F (b : Mask) := mean (fun c => f (joinMask (core b) c)) s
  let G (b : Mask) := mean (fun c => f (joinMask b c)) s
  let w (b : Mask) := ∏ i, bit l (b i)
  change 0 ≤ (∑ b, w b*F b)-(∑ b, w b*G b) ∧ (∑ b, w b*F b)-(∑ b, w b*G b) ≤ R
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  refine ⟨sum_nonneg (fun b _ => mul_nonneg (mass_nonneg hl b) (inner b).1),?_⟩
  have up := sum_le_sum (s:=univ) fun b _ => mul_le_mul_of_nonneg_left (inner b).2 (mass_nonneg hl b)
  rwa [← sum_mul,mass_sum,one_mul] at up

end Nonadditivity.SprinkledMask
