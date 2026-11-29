import CapacityGap.Tilt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiating the independent mask distribution. All derivatives here
are polynomial identities, including at the endpoints. -/
namespace Nonadditivity.MaskDerivative
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def bit (p : ℝ) (x : Bool) := if x then p else 1-p

def mean (f : (I → Bool) → ℝ) (p : ℝ) :=
  ∑ b, (∏ i, bit p (b i)) * f b

def increment (f : (I → Bool) → ℝ) (i : I) (b : I → Bool) :=
  f (Function.update b i true) - f (Function.update b i false)

private def omitWeight (p : ℝ) (i : I) (b : I → Bool) :=
  ∏ j ∈ univ.erase i, bit p (b j)

private theorem coordinate (p : ℝ) (f : (I → Bool) → ℝ) (i : I) :
    (∑ b : I → Bool, omitWeight p i b * (if b i then (1:ℝ) else -1) * f b) =
      mean (increment f i) p := by
  classical
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have at_i (x) (a) : form x a i = x := by simp [form, E]
  have elsewhere (x) (a) (j : I) (h : j ≠ i) : form x a j = a ⟨j,h⟩ := by
    simp [form,E,h]
  have upd (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [at_i]
    · simp [Function.update_of_ne h, elsewhere _ _ _ h]
  have om (x) (a) : omitWeight p i (form x a) = omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [elsewhere _ _ _ (Finset.ne_of_mem_erase hj)]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), at_i, ← om x a]
    rfl
  unfold mean
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (∏ j, bit p (b j)) * increment f i b),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  change omitWeight p i (form true a) * _ * _ + omitWeight p i (form false a) * _ * _ = _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, upd, at_i, om true]
  rw [mass true a, mass false a]
  simp only [bit, if_true, Bool.false_eq_true, if_false]
  ring

theorem mean_hasDerivAt (f : (I → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (mean f) (∑ i, mean (increment f i) p) p := by
  have db (x : Bool) : HasDerivAt (fun s => bit s x) (if x then 1 else -1) p := by
    cases x
    · simpa [bit] using (hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)
    · simpa [bit] using hasDerivAt_id p
  have h := HasDerivAt.fun_sum (u := (univ : Finset (I → Bool))) (fun b _ =>
    (HasDerivAt.fun_finsetProd (u := univ) (fun i _ => db (b i))).mul_const (f b))
  convert h using 1
  simp only [smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => (coordinate p f i).symm)

/-- A supermodular mask deficit has a convex Bernoulli average. The diagonal
second differences vanish because writing the same coordinate twice is idempotent. -/
theorem mean_convex (f : (I → Bool) → ℝ)
    (h : ∀ i j b, i ≠ j → 0 ≤ increment (increment f i) j b) :
    ConvexOn ℝ (Set.Icc 0 1) (mean f) := by
  let d (p : ℝ) := ∑ i, mean (increment f i) p
  let dd (p : ℝ) := ∑ i, ∑ j, mean (increment (increment f i) j) p
  have d1 (p : ℝ) : HasDerivAt (mean f) (d p) p := mean_hasDerivAt f p
  have d2 (p : ℝ) : HasDerivAt d (dd p) p :=
    HasDerivAt.fun_sum (fun i _ => mean_hasDerivAt (increment f i) p)
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := d) (f'' := dd) (convex_Icc 0 1)
    (fun p _ => (d1 p).continuousAt.continuousWithinAt)
    (fun p _ => (d1 p).hasDerivWithinAt) (fun p _ => (d2 p).hasDerivWithinAt) ?_
  intro p hp
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := interior_subset hp
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun b _ =>
    mul_nonneg (Finset.prod_nonneg (fun k _ => by cases b k <;>
      simp [bit, hp'.1, sub_nonneg.mpr hp'.2])) (by
        by_cases hij : i = j
        · subst j; simp [increment, Function.update_idem]
        · exact h i j b hij))))

/-- Marginalizing a second, independent, Bernoulli mask sends the retention
probability to p+(1-p)q. There is no independence assumption on f. -/
theorem mean_union (f : (I → Bool) → ℝ) (p q : ℝ) :
    mean (fun b => mean (fun c => f (fun i => b i || c i)) q) p =
      mean f (p+(1-p)*q) := by
  classical
  let g (i : I) (x : Bool × Bool) (y : Bool) := if (x.1 || x.2) = y then
    bit p x.1 * bit q x.2 else 0
  have row (i : I) (y : Bool) : (∑ x : Bool × Bool, g i x y) = bit (p+(1-p)*q) y := by
    cases y <;> simp [g, bit, Fintype.sum_prod_type] <;> ring
  have prod (b c y : I → Bool) :
      (∏ i, g i (b i, c i) (y i)) =
        if (fun i => b i || c i) = y then (∏ i, bit p (b i)) * ∏ i, bit q (c i) else 0 := by
    simp only [g, Fintype.prod_ite_zero, Finset.prod_mul_distrib, funext_iff]
  unfold mean
  have weight (y : I → Bool) : (∏ i, bit (p+(1-p)*q) (y i)) =
      ∑ x : I → Bool × Bool, ∏ i, g i (x i) (y i) := by
    calc
      _ = ∏ i, ∑ x, g i x (y i) := Finset.prod_congr rfl (fun i _ => (row i _).symm)
      _ = _ := Fintype.prod_sum _
  simp_rw [weight, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (I → Bool))) (t := (Finset.univ : Finset (I → Bool × Bool)))]
  let E := Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)
  rw [← E.symm.sum_comp (fun x => ∑ y, (∏ i, g i (x i) (y i)) * f y), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change _ = ∑ y, (∏ i, g i (b i, c i) (y i)) * f y
  simp_rw [prod, ite_mul, zero_mul]
  simp [mul_assoc]

/-- Expected increment over eligible coordinates, with the probability of
eligibility retained in the normalization. This is equation (5) of the paper. -/
theorem eligible_slope (f : (I → Bool) → ℝ) (p : ℝ) :
    mean (fun b => ∑ i, if b i then 0 else f (Function.update b i true) - f b) p =
      (1-p) * deriv (mean f) p := by
  classical
  rw [(mean_hasDerivAt f p).deriv, Finset.mul_sum]
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let E := Equiv.funSplitAt i Bool
  let form (x : Bool) (a : {j : I // j ≠ i} → Bool) := E.symm (x,a)
  have hi (x) (a) : form x a i = x := by simp [form,E]
  have hu (x y) (a) : Function.update (form x a) i y = form y a := by
    funext j
    by_cases h : j = i
    · subst j; simp [hi]
    · simp [form,E,h,Function.update_of_ne]
  have om (x) (a) : omitWeight p i (form x a) = omitWeight p i (form false a) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [form,E,Finset.ne_of_mem_erase hj]
  have mass (x) (a) : (∏ j, bit p (form x a j)) = bit p x * omitWeight p i (form false a) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi, ← om x a]
    rfl
  rw [← E.symm.sum_comp, ← E.symm.sum_comp (fun b => (1-p) * ((∏ j, bit p (b j)) * increment f i b)),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [show ∀ x, E.symm (x,a) = form x a from fun _ => rfl, increment, hu, hi]
  rw [mass true a, mass false a]
  simp [bit]
  ring

end
end Nonadditivity.MaskDerivative
