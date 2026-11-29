import CapacityGap.TreeBudget
import CapacityGap.NodeEntropy
import Mathlib.Algebra.BigOperators.Field

/-! Exact chain rule and error bookkeeping at each node of a cq word
ensemble, including answers of probability zero. -/
noncomputable section
namespace Nonadditivity.PosteriorEntropy
open Entropy Channels TreeBudget
open scoped Matrix ComplexOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype d] [DecidableEq d] [Nonempty d]

def cell (s : Finset X) (f : X → Y) (y : Y) := s.filter (fun x => f x = y)

omit [DecidableEq X] in
theorem cell_sum {G : Type*} [AddCommMonoid G] (s : Finset X) (f : X → Y) (g : X → G) :
    (∑ y, ∑ x ∈ cell s f y, g x) = ∑ x ∈ s, g x := by
  simp only [cell,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

def posterior (s : Finset X) : DensityMatrix d :=
  if h : 0 < mass p s then
    DensityMatrix.mixture (fun x : s => p x / mass p s) (fun x => div_nonneg (hp x) h.le)
      (by rw [← Finset.sum_div,Finset.sum_coe_sort]; exact div_self h.ne') (fun x : s => ρ x)
  else maximallyMixed d

omit [DecidableEq X] in
theorem weighted_posterior (s : Finset X) :
    (mass p s : ℂ) • (posterior p hp ρ s).matrix = ∑ x ∈ s, (p x:ℂ) • (ρ x).matrix := by
  by_cases h : 0 < mass p s
  · simp only [posterior, dif_pos h, DensityMatrix.mixture_matrix,Finset.smul_sum,smul_smul]
    rw [← Finset.sum_coe_sort s (fun x => (p x:ℂ) • (ρ x).matrix)]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    rw [Complex.ofReal_div]
    field_simp [show (mass p s : ℂ) ≠ 0 by exact_mod_cast h.ne']
  · have hz : mass p s = 0 := le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun x _ => hp x)
    rw [hz,Complex.ofReal_zero,zero_smul]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have ub := Finset.single_le_sum (f := p) (fun y _ => hp y) hx
    change p x ≤ mass p s at ub
    rw [hz] at ub
    simp [le_antisymm ub (hp x)]

def prob (s : Finset X) (f : X → Y) (y : Y) := mass p (cell s f y) / mass p s

omit [DecidableEq X] in
theorem prob_sum (s : Finset X) (f : X → Y) (h : 0 < mass p s) : ∑ y, prob p s f y = 1 := by
  simp only [prob,← Finset.sum_div,mass,cell_sum]
  exact div_self h.ne'

omit [DecidableEq X] [Fintype Y] in
theorem prob_pos (hp : ∀ x, 0 ≤ p x) (s : Finset X) (f : X → Y) (y : Y) : 0 ≤ prob p s f y :=
  div_nonneg (Finset.sum_nonneg fun x _ => hp x) (Finset.sum_nonneg fun x _ => hp x)

omit [DecidableEq X] in
theorem average_children (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    DensityMatrix.mixture (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
      (fun y => posterior p hp ρ (cell s f y)) = posterior p hp ρ s := by
  apply DensityMatrix.ext
  apply (smul_right_injective (Matrix d d ℂ) (show (mass p s:ℂ) ≠ 0 by exact_mod_cast h.ne'))
  simp only [DensityMatrix.mixture_matrix, Finset.smul_sum, smul_smul]
  have mul (y : Y) : (mass p s : ℂ) * (prob p s f y : ℂ) = mass p (cell s f y) := by
    rw [prob, Complex.ofReal_div]
    field_simp [show (mass p s : ℂ) ≠ 0 by exact_mod_cast h.ne']
  simp only [mul, weighted_posterior, cell_sum]

/-- Unnormalized classical entropy, valid also at an empty cell. -/
def weightedEntropy (s : Finset X) := mass p s * Real.log (mass p s) - ∑ x ∈ s, p x * Real.log (p x)

/-- P(cell) times its Holevo information minus a third of its classical entropy. -/
def score (s : Finset X) := mass p s * (posterior p hp ρ s).vonNeumann -
  ∑ x ∈ s, p x*(ρ x).vonNeumann - weightedEntropy p s / 3

omit [DecidableEq X] [Fintype Y] in
theorem weighted_probability (s : Finset X) (f : X → Y) (h : 0 < mass p s) (y : Y) :
    mass p s * prob p s f y = mass p (cell s f y) := by
  unfold prob
  field_simp [h.ne']

omit [DecidableEq X] in
theorem entropy_chain (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    weightedEntropy p s - ∑ y, weightedEntropy p (cell s f y) = mass p s * shannon (prob p s f) := by
  have e (y : Y) : mass p s * (prob p s f y * Real.log (prob p s f y)) =
      mass p (cell s f y) * Real.log (mass p (cell s f y)) -
      mass p (cell s f y)*Real.log (mass p s) := by
    rw [← mul_assoc, weighted_probability p s f h,prob]
    by_cases z : mass p (cell s f y) = 0
    · simp [z]
    · rw [Real.log_div z h.ne']; ring
  have total : (∑ y, mass p (cell s f y)) = mass p s := cell_sum s f p
  simp only [weightedEntropy,shannon,mul_neg,Finset.mul_sum,e,Finset.sum_sub_distrib,cell_sum,
    ← Finset.sum_mul,total]
  ring

omit [DecidableEq X] in
theorem score_chain (s : Finset X) (f : X → Y) (h : 0 < mass p s) :
    score p hp ρ s - ∑ y, score p hp ρ (cell s f y) =
      mass p s * ((posterior p hp ρ s).vonNeumann -
        (∑ y, prob p s f y * (posterior p hp ρ (cell s f y)).vonNeumann) - shannon (prob p s f)/3) := by
  have chain := entropy_chain p s f h
  have mulsum : mass p s * (∑ y, prob p s f y*(posterior p hp ρ (cell s f y)).vonNeumann) =
      ∑ y, mass p (cell s f y) * (posterior p hp ρ (cell s f y)).vonNeumann := by
    simp only [Finset.mul_sum,← mul_assoc,weighted_probability p s f h]
  simp only [score,Finset.sum_sub_distrib,cell_sum,← Finset.sum_div]
  rw [mul_sub,mul_sub,mulsum]
  linarith only [chain]

omit [DecidableEq X] in
theorem posterior_univ [Fintype X] (hs : ∑ x, p x=1) :
    posterior p hp ρ Finset.univ = DensityMatrix.mixture p hp hs ρ := by
  have m : mass p Finset.univ=1 := hs
  have h := weighted_posterior p hp ρ Finset.univ
  rw [m,Complex.ofReal_one,one_smul] at h
  exact DensityMatrix.ext h

end Nonadditivity.PosteriorEntropy
