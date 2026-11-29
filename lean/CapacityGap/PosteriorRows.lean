import CapacityGap.PosteriorEntropy
import CapacityGap.PosteriorLists

/-! A question selected at a real node of the recovery tree either extracts
a heavy word or controls the posterior error by its share of the row budget. -/
noncomputable section
namespace Nonadditivity.PosteriorRows
open Finset Entropy TreeBudget PosteriorEntropy PosteriorLists
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (p : X → ℝ)

def restricted (s : Finset X) (x : X) := if x ∈ s then p x / mass p s else 0

theorem normalized (s : Finset X) (h : 0 < mass p s) : ∑ x, restricted p s x = 1 := by
  simp only [restricted, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div]
  exact div_self h.ne'

omit [Fintype Y] in
theorem answer (s : Finset X) (f : X → Y) (y : Y) :
    answerMass (restricted p s) f y = prob p s f y := by
  classical
  calc
    _ = ∑ x, if x ∈ cell s f y then p x/mass p s else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases xs : x∈s <;> by_cases eq : f x=y <;> simp [restricted,cell,xs,eq]
    _ = _ := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sum_div]
      rfl

theorem select {q : ℕ} (hq : 0 < q) (s : Finset X) (h : 0 < mass p s) (hp : ∀ x, 0 ≤ p x)
    (f : Fin q → X → Y) (L B : ℝ) (hL : 0 < L) (hB : 0 < B)
    (hc : ∀ D : Fin q → Finset Y, (∀ i, ((D i).card:ℝ) ≤ Real.exp (7*L/8)) →
      ((univ.filter (fun x : X => (9:ℝ)/100*q ≤ (univ.filter (fun i => f i x ∈ D i)).card)).card:ℝ) ≤ B)
    (e : Fin q → ℝ) (he : ∀ i, 0 ≤ e i) :
    (∃ x ∈ s, ((1:ℝ)/200/B)*mass p s ≤ p x) ∨
      (∃ i, 3*L/4 ≤ shannon (prob p s (f i)) ∧ (q:ℝ)*e i ≤ 3*∑ j, e j) := by
  classical
  let A := univ.filter fun i => 3*L/4 ≤ shannon (prob p s (f i))
  by_cases small : 3*(A.card:ℝ) < q
  · left
    have comp : Aᶜ = univ.filter (fun i => shannon (prob p s (f i)) < 3*L/4) := by
      ext i; simp [A,not_le]
    have card := Finset.card_add_card_compl A
    simp only [Fintype.card_fin] at card
    have c : (A.card:ℝ)+(Aᶜ.card:ℝ) = q := by exact_mod_cast card
    have low : (2:ℝ)/3*q ≤ (Aᶜ.card:ℝ) := by linarith
    rw [comp] at low
    have pos (x) : 0 ≤ restricted p s x := by
      unfold restricted
      split
      · exact div_nonneg (hp x) h.le
      · exact le_rfl
    obtain ⟨x,hx⟩ := atom_at_low_node hq _ pos (normalized p s h) f L B hL hB hc (by
      simpa only [answer,shannon] using low)
    by_cases xs : x ∈ s
    · exact ⟨x,xs,(le_div_iff₀ h).mp (by simpa [restricted,xs] using hx)⟩
    · simp only [restricted,if_neg xs] at hx
      exact False.elim ((not_le_of_gt (by positivity)) hx)
  · right
    have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
    have card : (q:ℝ) ≤ 3*(A.card:ℝ) := le_of_not_gt small
    have ne : A.Nonempty := by
      by_contra! z
      rw [z] at card
      simp only [card_empty,Nat.cast_zero,mul_zero] at card
      linarith only [qpos,card]
    obtain ⟨i,hi,min⟩ := A.exists_min_image e ne
    have hs := sum_le_sum (fun j (hj : j∈A) => min j hj)
    simp only [sum_const, nsmul_eq_mul] at hs
    have sub := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun j _ _ => he j)
    refine ⟨i,(mem_filter.mp hi).2,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right card (he i),hs,sub]

end Nonadditivity.PosteriorRows
