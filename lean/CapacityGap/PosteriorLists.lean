import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! Construct the lists and locate the heavy atom at a low-entropy node
directly from its posterior distribution. -/
noncomputable section
namespace Nonadditivity.PosteriorLists
open Finset

variable {Y X : Type*} [Fintype Y] [DecidableEq Y] [Fintype X] [DecidableEq X]

theorem entropy_list (q : Y → ℝ) (hq : ∀ y, 0 ≤ q y) (sum : ∑ y, q y = 1)
    (t : ℝ) (_ht : 0 < t) :
    let D := univ.filter (fun y => Real.exp (-t) ≤ q y)
    (D.card:ℝ) ≤ Real.exp t ∧ t * (∑ y ∈ Dᶜ, q y) ≤ -(∑ y, q y * Real.log (q y)) := by
  classical
  let D := univ.filter (fun y => Real.exp (-t) ≤ q y)
  change (D.card:ℝ) ≤ _ ∧ t * (∑ y ∈ Dᶜ, q y) ≤ _
  have weight (A : Finset Y) : (∑ y ∈ A, q y) ≤ 1 :=
    sum ▸ sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun y _ _ => hq y)
  have one (y : Y) : q y ≤ 1 := by simpa using weight {y}
  have logs (y : Y) : 0 ≤ -(q y * Real.log (q y)) := neg_nonneg.mpr <|
    mul_nonpos_of_nonneg_of_nonpos (hq y) (Real.log_nonpos (hq y) (one y))
  constructor
  · have l := sum_le_sum (s := D) (fun y hy => (mem_filter.mp hy).2)
    have card : (D.card:ℝ) * Real.exp (-t) ≤ 1 := by simpa using l.trans (weight D)
    rw [Real.exp_neg] at card
    rwa [← div_eq_mul_inv, div_le_one (Real.exp_pos t)] at card
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ y ∈ Dᶜ, -(q y * Real.log (q y)) := by
        apply sum_le_sum
        intro y hy
        by_cases z : q y = 0
        · simp [z]
        · have hlt : q y < Real.exp (-t) := by
            by_contra! h
            exact (mem_compl.mp hy) (mem_filter.mpr ⟨mem_univ _,h⟩)
          have hlog := Real.log_le_log (lt_of_le_of_ne (hq y) (Ne.symm z)) hlt.le
          rw [Real.log_exp] at hlog
          nlinarith only [mul_le_mul_of_nonneg_left hlog (hq y)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => logs y)

/-- If the normalized agreement count has mean greater than the threshold,
and only B words can meet that threshold, the posterior has a heavy atom. -/
theorem atom_of_agreement (p score : X → ℝ) (hp : ∀ x, 0 ≤ p x) (sum : ∑ x, p x = 1)
    {r η B : ℝ} (hη : 0 < η) (hB : 0 < B) (hr : 0 ≤ r) (hscore : ∀ x, score x ≤ 1)
    (count : ((univ.filter (fun x => r ≤ score x)).card:ℝ) ≤ B)
    (mean : r+η ≤ ∑ x, p x * score x) :
    ∃ x, η/B ≤ p x := by
  classical
  let A := univ.filter (fun x => r ≤ score x)
  have each (x : X) : p x*score x ≤ p x*r + (if x ∈ A then p x else 0) := by
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      nlinarith only [mul_nonneg (hp x) hr, mul_le_mul_of_nonneg_left (hscore x) (hp x)]
    · rw [if_neg hx, add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))) (hp x)
  have m := mean.trans (sum_le_sum (fun x _ => each x))
  simp only [sum_add_distrib, ← Finset.sum_mul, sum, one_mul, ← sum_filter] at m
  have mA : η ≤ ∑ x ∈ A, p x := by simpa [Finset.filter_mem_eq_inter] using (le_of_add_le_add_left m)
  by_contra! no
  have ne : A.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at mA
    linarith only [hη,mA]
  have small := sum_lt_sum_of_nonempty ne (fun x _ => no x)
  have upper : (A.card:ℝ)*(η/B) ≤ η := by
    calc
      _ ≤ B*(η/B) := mul_le_mul_of_nonneg_right count (div_nonneg hη.le hB.le)
      _ = _ := by field_simp
  simp only [sum_const, nsmul_eq_mul] at small
  exact (not_lt_of_ge mA) (small.trans_le upper)

/-- Pushforward mass for the answer to a single classical question. -/
def answerMass (p : X → ℝ) (f : X → Y) (y : Y) := ∑ x, if f x = y then p x else 0

omit [Fintype Y] [DecidableEq X] in
theorem list_mass (p : X → ℝ) (f : X → Y) (D : Finset Y) :
    ∑ y ∈ D, answerMass p f y = ∑ x, if f x ∈ D then p x else 0 := by
  unfold answerMass
  rw [Finset.sum_comm]
  simp

/-- With fewer than one third high-entropy rows, list recovery produces a
posterior atom of mass at least 0.005/B. All lists are built from the given
posterior; the word law can have zero probabilities. -/
theorem atom_at_low_node {q : ℕ} (hq : 0 < q) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (f : Fin q → X → Y) (L B : ℝ) (hL : 0 < L) (hB : 0 < B)
    (hc : ∀ D : Fin q → Finset Y, (∀ i, ((D i).card:ℝ) ≤ Real.exp (7*L/8)) →
      ((univ.filter (fun x : X => (9:ℝ)/100*q ≤ (univ.filter (fun i => f i x ∈ D i)).card)).card:ℝ) ≤ B)
    (low : (2:ℝ)/3*q ≤ ((univ.filter (fun i => -(∑ y, answerMass p (f i) y *
        Real.log (answerMass p (f i) y)) < 3*L/4)).card:ℝ)) :
    ∃ x, ((1:ℝ)/200)/B ≤ p x := by
  classical
  let μ (i) := answerMass p (f i)
  let R := univ.filter (fun i => -(∑ y, μ i y * Real.log (μ i y)) < 3*L/4)
  let t := 7*L/8
  let D (i) := univ.filter (fun y => Real.exp (-t) ≤ μ i y)
  have ht : 0 < t := by dsimp [t]; positivity
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have pos (i y) : 0 ≤ μ i y := sum_nonneg fun x _ => by split <;> simp [hp]
  have total (i) : ∑ y, μ i y = 1 := by
    have h := list_mass p (f i) univ
    simpa [μ,hs] using h
  have markov (i) := entropy_list (μ i) (pos i) (total i) t ht
  have inside (i) (hi : i ∈ R) : (1:ℝ)/7 ≤ ∑ y ∈ D i, μ i y := by
    have hrow := (mem_filter.mp hi).2
    have hm := (markov i).2
    have all := Finset.sum_add_sum_compl (D i) (μ i)
    rw [total] at all
    change t * (∑ y ∈ (D i)ᶜ, μ i y) ≤ _ at hm
    have comp : (∑ y ∈ (D i)ᶜ, μ i y) ≤ 6/7 := by
      apply (mul_le_mul_iff_of_pos_left ht).mp
      dsimp [t] at *
      linarith only [hm, hrow]
    linarith only [comp,all]
  let hits (x : X) := univ.filter fun i => f i x ∈ D i
  let score (x : X) := ((hits x).card:ℝ)/q
  have scored (x) : score x ≤ 1 := (div_le_one hq').mpr (by
    have hnat : (hits x).card ≤ q := by simpa using Finset.card_le_univ (hits x)
    exact_mod_cast hnat)
  have recover := hc D (fun i => (markov i).1)
  have equiv (x : X) : (9:ℝ)/100 ≤ score x ↔ (9:ℝ)/100*q ≤ (hits x).card := le_div_iff₀ hq'
  apply atom_of_agreement p score hp hs (by norm_num : 0 < (1:ℝ)/200) hB (by norm_num : 0 ≤ (9:ℝ)/100) scored
  · simpa only [equiv, hits] using recover
  · have link : (∑ x, p x*score x) * q = ∑ i, ∑ y ∈ D i, μ i y := by
      simp_rw [show ∀ i, (∑ y ∈ D i, μ i y) = ∑ x, if f i x ∈ D i then p x else 0 from fun i => list_mass p (f i) _]
      rw [sum_comm, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [show p x*score x*(q:ℝ) = ((hits x).card:ℝ)* p x by dsimp [score]; field_simp]
      simp [hits, ← Finset.sum_filter]
    have first := Finset.sum_le_sum (s := R) (fun i hi => inside i hi)
    have second : (∑ i ∈ R, ∑ y ∈ D i, μ i y) ≤ ∑ i, ∑ y ∈ D i, μ i y :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun i _ _ => Finset.sum_nonneg (fun y _ => pos i y))
    have lo : (2:ℝ)/3*q ≤ (R.card:ℝ) := low
    simp only [sum_const,nsmul_eq_mul] at first
    apply (mul_le_mul_iff_of_pos_right hq').mp
    rw [link]
    linarith only [first,second,lo,hq']

end Nonadditivity.PosteriorLists
