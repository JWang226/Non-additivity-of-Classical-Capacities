import CapacityGap.PosteriorEntropy
import Nonadditivity.EntropyMixtures

/-! Physical entropy and error costs of each query on a posterior ensemble. -/
noncomputable section
namespace Nonadditivity.TreeNodes
open Entropy Channels TreeBudget PosteriorEntropy
open scoped Matrix ComplexOrder MatrixOrder
variable {X Y d : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype d] [DecidableEq d] [Nonempty d]
variable (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (ρ : X → DensityMatrix d)

omit [DecidableEq X] in
theorem weighted_accept (s : Finset X) (E : Matrix d d ℂ) :
    mass p s * ((posterior p hp ρ s).matrix * E).trace.re =
      ∑ x ∈ s, p x * ((ρ x).matrix * E).trace.re := by
  have h := congrArg (fun A : Matrix d d ℂ => (A*E).trace.re) (weighted_posterior p hp ρ s)
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

omit [DecidableEq X] [AddCommGroup Y] in
theorem weighted_error (s : Finset X) (f : X → Y) (E : Y → Matrix d d ℂ) (h : 0 < mass p s) :
    mass p s * (∑ y, prob p s f y * (1-((posterior p hp ρ (cell s f y)).matrix*E y).trace.re)) =
      ∑ x ∈ s, p x * (1-((ρ x).matrix*E (f x)).trace.re) := by
  simp only [Finset.mul_sum,← mul_assoc,weighted_probability p s f h,mul_sub,mul_one,
    weighted_accept,Finset.sum_sub_distrib]
  have total : (∑ y, mass p (cell s f y)) = mass p s := cell_sum s f p
  rw [total]
  congr 1
  rw [← cell_sum s f (fun x => p x*((ρ x).matrix*E (f x)).trace.re)]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
    rw [(Finset.mem_filter.mp hx).2]

omit [DecidableEq X] in
theorem high (s : Finset X) (f : X → Y) (E : Y → Matrix d d ℂ) (h : 0 < mass p s)
    (h₀ : ∀ y, 0 ≤ E y) (h₁ : ∀ y, E y ≤ 1) (H ω : ℝ) (hH : 1 ≤ H) (hω : 0 ≤ ω)
    (hh : Real.log H ≤ 2*shannon (prob p s f)/3)
    (pack : ∑ y, E y ≤ (H*Real.exp ω) • (1 : Matrix d d ℂ)) :
    (∑ y, score p hp ρ (cell s f y)) - (ω+Real.log 2)*mass p s -
        Real.log (Fintype.card Y) * (∑ x ∈ s, p x*(1-((ρ x).matrix*E (f x)).trace.re)) ≤ score p hp ρ s := by
  have node := NodeEntropy.high_node (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
    (fun y => posterior p hp ρ (cell s f y)) E h₀ h₁ H ω hH hω hh pack
  dsimp only at node
  rw [average_children p hp ρ s f h] at node
  have scaled := mul_le_mul_of_nonneg_left node h.le
  have he := weighted_error p hp ρ s f E h
  have hc := score_chain p hp ρ s f h
  linarith only [hc,scaled,congrArg (· * Real.log (Fintype.card Y)) he]

omit [DecidableEq X] in
theorem zero_score (s : Finset X) (h : mass p s = 0) : score p hp ρ s = 0 := by
  have z (x) (hx : x ∈ s) : p x = 0 := by
    have h' : p x ≤ mass p s := Finset.single_le_sum (f:=p) (fun y _ => hp y) hx
    rw [h] at h'
    exact le_antisymm h' (hp x)
  simp only [score,weightedEntropy,h,zero_mul, zero_sub]
  rw [Finset.sum_eq_zero (fun x hx => by rw [z x hx, zero_mul]),
    Finset.sum_eq_zero (fun x hx => by rw [z x hx, zero_mul])]
  ring

omit [DecidableEq X] in
theorem singleton_score (x : X) : score p hp ρ {x} = 0 := by
  by_cases z : p x = 0
  · exact zero_score p hp ρ _ (by simp [mass,z])
  have h := weighted_posterior p hp ρ {x}
  simp only [mass, Finset.sum_singleton] at h
  have heq := smul_right_injective (Matrix d d ℂ) (show (p x:ℂ) ≠ 0 by exact_mod_cast z) h
  simp [score, weightedEntropy, mass, DensityMatrix.ext heq]

theorem atom (s : Finset X) (x : X) (hx : x ∈ s) (h : 0 < mass p s) :
    score p hp ρ (s.erase x) - (Real.log 2/3)*mass p s ≤ score p hp ρ s := by
  let f (y : X) := decide (y=x)
  have eq₁ : cell s f true = {x} := by ext y; simp [cell,f]; grind
  have eq₀ : cell s f false = s.erase x := by ext y; simp [cell,f]; grind
  have conc := EntropyMixtures.densityMatrix_mixture_entropy_concave (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
    (fun y => posterior p hp ρ (cell s f y))
  rw [average_children p hp ρ s f h] at conc
  have bits := shannon_le_log_card (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
  simp only [Fintype.card_bool,Nat.cast_ofNat] at bits
  have chain := score_chain p hp ρ s f h
  rw [Fintype.sum_bool,eq₁,eq₀,singleton_score] at chain
  linarith only [chain,mul_le_mul_of_nonneg_left conc h.le,mul_le_mul_of_nonneg_left bits h.le]

end Nonadditivity.TreeNodes
