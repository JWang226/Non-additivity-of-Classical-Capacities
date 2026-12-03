import CapacityGap.TreeRecovery
import CapacityGap.SchurRectangle

/-! The list-recovery hypothesis and its entropy consequence for one query block. -/

noncomputable section
namespace Nonadditivity.NonadditiveList

open Finset Entropy Channels
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- At most `B` words agree with lists of at most `⌈p^0.9⌉` answers
on at least seven percent of the queries. -/
def Recovers {q : ℕ} {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : Fin q → X → Y) (p B : ℕ) : Prop :=
  ∀ D : Fin q → Finset Y, (∀ i, (D i).card ≤ ⌈(p : ℝ) ^ ((9 : ℝ) / 10)⌉₊) →
    (univ.filter fun x : X =>
      (7 : ℝ) / 100 * q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ)).card ≤ B

/-- The same fixed rows and the same word bound satisfy the list hypothesis
used by the entropy-tree proof. -/
theorem tree_condition {q p B : ℕ} (hp : 1 ≤ p) {X Y : Type*} [Fintype X] [DecidableEq Y]
    {f : Fin q → X → Y} (h : Recovers f p B) (D : Fin q → Finset Y)
    (hD : ∀ i, ((D i).card : ℝ) ≤ Real.exp (7 * Real.log p / 8)) :
    ((univ.filter fun x : X =>
      (9 : ℝ) / 100 * q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ)).card : ℝ) ≤ B := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have width : Real.exp (7 * Real.log p / 8) ≤ (p : ℝ) ^ ((9 : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < p), Real.exp_le_exp]
    linarith only [Real.log_nonneg hp']
  have bound := h D fun i =>
    (Nat.cast_le (α := ℝ)).mp ((hD i).trans (width.trans (Nat.le_ceil _)))
  exact_mod_cast (Finset.card_le_card (show
    (univ.filter fun x : X => (9 : ℝ) / 100 * q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ))
      ⊆ (univ.filter fun x : X => (7 : ℝ) / 100 * q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ)) by
      intro x hx
      apply mem_filter.mpr
      exact ⟨mem_univ x, (by linarith only [Nat.cast_nonneg (α := ℝ) q] :
        (7 : ℝ) / 100 * q ≤ (9 : ℝ) / 100 * q).trans (mem_filter.mp hx).2⟩)).trans bound

/-- A word distribution with no atom above `1/(100 B)` has mean query
entropy at least `0.828 log p`. Both logarithms and entropies are in nats. -/
theorem mean_answer_entropy {p q B : ℕ} (hp : 1 < p) (hB : 0 < B)
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : Fin q → X → Y) (h : Recovers f p B)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (small : ∀ x, w x ≤ 1 / (100 * (B : ℝ))) :
    (828 : ℝ) / 1000 * Real.log p * q ≤
      ∑ i, -(∑ y, PosteriorLists.answerMass w (f i) y *
        Real.log (PosteriorLists.answerMass w (f i) y)) := by
  classical
  let t := Real.log p * (9 / 10)
  let μ (i) := PosteriorLists.answerMass w (f i)
  let D (i) := univ.filter fun y => Real.exp (-t) ≤ μ i y
  let hits (x : X) := univ.filter fun i => f i x ∈ D i
  let A := univ.filter fun x : X => (7 : ℝ) / 100 * q ≤ ((hits x).card : ℝ)
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have ht : 0 < t := mul_pos (Real.log_pos hp') (by norm_num)
  have pos (i y) : 0 ≤ μ i y := sum_nonneg fun x _ => by split <;> simp [hw]
  have total (i) : ∑ y, μ i y = 1 := by
    simpa [μ, hs] using PosteriorLists.list_mass w (f i) univ
  have row (i) := PosteriorLists.entropy_list (μ i) (pos i) (total i) t ht
  have size : A.card ≤ B := h D fun i => by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (row i).1.trans
    rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < p)]
    exact Nat.le_ceil _
  have heavy_mass : ∑ x ∈ A, w x ≤ (1 : ℝ) / 100 := calc
    _ ≤ ∑ _x ∈ A, 1 / (100 * (B : ℝ)) := sum_le_sum fun x _ => small x
    _ = (A.card : ℝ) * (1 / (100 * (B : ℝ))) := by simp
    _ ≤ B * (1 / (100 * (B : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
    _ = _ := by field_simp
  have hit_bound (x : X) : ((hits x).card : ℝ) * w x ≤
      (7 / 100 * q) * w x + (q : ℝ) * (if x ∈ A then w x else 0) := by
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      have hc : (hits x).card ≤ q := by simpa using Finset.card_le_univ (hits x)
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hw x)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (hw x)))
    · rw [if_neg hx, mul_zero, add_zero]
      apply mul_le_mul_of_nonneg_right _ (hw x)
      exact le_of_not_ge (fun hh => hx (mem_filter.mpr ⟨mem_univ _, hh⟩))
  have link : ∑ i, ∑ y ∈ D i, μ i y = ∑ x, ((hits x).card : ℝ) * w x := by
    simp_rw [show ∀ i, (∑ y ∈ D i, μ i y) = ∑ x, if f i x ∈ D i then w x else 0
      from fun i => PosteriorLists.list_mass w (f i) _]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp [hits, ← Finset.sum_filter]
  have listed : ∑ i, ∑ y ∈ D i, μ i y ≤ (8 : ℝ) / 100 * q := calc
    _ = _ := link
    _ ≤ _ := sum_le_sum fun x _ => hit_bound x
    _ = (7 / 100 * q) + q * ∑ x ∈ A, w x := by
      simp [sum_add_distrib, ← Finset.mul_sum, hs]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left heavy_mass (Nat.cast_nonneg (α := ℝ) q)]
  have all : (∑ i, ∑ y ∈ D i, μ i y) + (∑ i, ∑ y ∈ (D i)ᶜ, μ i y) = q := by
    rw [← sum_add_distrib]
    simp_rw [sum_add_sum_compl, total]
    simp
  have complement : (92 : ℝ) / 100 * q ≤ ∑ i, ∑ y ∈ (D i)ᶜ, μ i y := by
    linarith only [listed, all]
  calc
    _ = t * (92 / 100 * q) := by dsimp [t]; ring
    _ ≤ t * ∑ i, ∑ y ∈ (D i)ᶜ, μ i y := mul_le_mul_of_nonneg_left complement ht.le
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun i _ => (row i).2

end Nonadditivity.NonadditiveList
