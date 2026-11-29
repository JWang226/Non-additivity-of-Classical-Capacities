import CapacityGap.TreeRecovery

/-! Summing actual cq conditional information for separate channel uses.
The word coordinates can have different finite alphabets in different
uses, and their joint law is arbitrary. -/
noncomputable section
namespace Nonadditivity.BlockRecovery
open Finset Entropy TreeBudget PosteriorEntropy
open scoped Matrix MatrixOrder ComplexOrder
variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
/-- Condition successively on heterogeneous coordinates. Node charges are
weighted on the original full words, so summing over prefixes preserves
the same global error law even for correlated words. -/
theorem sum_questions (D : Finset X → ℝ) (leaf : ∀ s : Finset X, s.card≤1 → 0≤D s)
    (n : ℕ) (Y : Fin n → Type*) [∀ j,Fintype (Y j)] [∀ j,DecidableEq (Y j)]
    (f : ∀ i, X → Y i) (cost : Fin n → X → ℝ)
    (node : ∀ i s, (∑ y, D (cell s (f i) y)) - (∑ x ∈ s, cost i x) ≤ D s)
    (s : Finset X) (separates : ∀ x ∈ s, ∀ y ∈ s, (∀ i, f i x=f i y) → x=y) :
    -(∑ x ∈ s, ∑ i, cost i x) ≤ D s := by
  induction n generalizing s with
  | zero =>
    simpa using leaf s (Finset.card_le_one.mpr fun x hx y hy => separates x hx y hy (fun i => Fin.elim0 i))
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    let h (i : Fin n) := cost i.succ
    have tail (y : Y 0) : -(∑ x ∈ cell s (f 0) y, ∑ i : Fin n, h i x) ≤ D (cell s (f 0) y) := by
      apply ih (fun i => Y i.succ) g h (fun i => node i.succ)
      intro x hx z hz agree
      have a := (mem_filter.mp hx)
      have b := (mem_filter.mp hz)
      apply separates x a.1 z b.1
      intro i
      exact Fin.cases (a.2.trans b.2.symm) (fun j => agree j) i
    have prev := sum_le_sum (s:=univ) fun y _ => tail y
    rw [Finset.sum_neg_distrib,cell_sum] at prev
    have first := node 0 s
    simp only [Fin.sum_univ_succ,Finset.sum_add_distrib]
    dsimp only [h] at prev
    linarith only [prev,first]

variable {K V d : Type*} [Fintype X] [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype V] [DecidableEq V]
    [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] [Fintype X] in
/-- Cost of a block for which list recovery is unavailable. -/
theorem exceptional (p : X → ℝ) (hp : ∀ x,0≤p x) (ρ : X → DensityMatrix d)
    (s : Finset X) (f : X → V) (h : 0<mass p s) :
    (∑ y, score p hp ρ (cell s f y)) - (Real.log (Fintype.card V)/3)*mass p s ≤ score p hp ρ s := by
  have chain := score_chain p hp ρ s f h
  have conc := EntropyMixtures.densityMatrix_mixture_entropy_concave (prob p s f) (prob_pos p hp s f)
    (prob_sum p s f h) (fun y => posterior p hp ρ (cell s f y))
  rw [average_children p hp ρ s f h] at conc
  have card := shannon_le_log_card (prob p s f) (prob_pos p hp s f) (prob_sum p s f h)
  linarith only [chain,mul_le_mul_of_nonneg_left conc h.le,mul_le_mul_of_nonneg_left card h.le]

omit [DecidableEq X] [AddCommGroup V] [Fintype X] [Field K] [Fintype K] [DecidableEq K] [Module K V] [FiniteDimensional K V] in
/-- At a block node, conditioning the original word states on block labels
preserves each measured row's total Born error. -/
theorem posterior_test_error (p : X → ℝ) (hp : ∀ x,0≤p x) (ρ : X → DensityMatrix d)
    (s : Finset X) (f : X → V) (g : V → K) (E : K → Matrix d d ℂ) (h : 0<mass p s) :
    mass p s * (∑ v, prob p s f v * (1-((posterior p hp ρ (cell s f v)).matrix*E (g v)).trace.re)) =
        ∑ x ∈ s, p x*(1-((ρ x).matrix*E (g (f x))).trace.re) :=
  TreeNodes.weighted_error p hp ρ s f (fun v => E (g v)) h

omit [DecidableEq X] [Fintype X] in
theorem regular {q : ℕ} (hq : 0<q) (p : X → ℝ) (hp : ∀ x,0≤p x) (ρ : X → DensityMatrix d)
    (s : Finset X) (f : X → V) (h : 0<mass p s) (g : Fin q → V →ₗ[K] K)
    (E : Fin q → K → Matrix d d ℂ) (h₀ : ∀ i y,0≤E i y) (h₁ : ∀ i y,E i y≤1)
    (L B H ω : ℝ) (hL : L=Real.log (Fintype.card K)) (hpos : 0<L) (hB : 0<B)
    (hH : 1≤H) (hω : 0≤ω) (smallH : Real.log H≤L/2)
    (pack : ∀ i, ∑ y, E i y≤(H*Real.exp ω) • (1 : Matrix d d ℂ))
    (hc : ∀ Z : Fin q → Finset K, (∀ i, ((Z i).card:ℝ)≤Real.exp (7*L/8)) →
      ((univ.filter (fun v : V => (9:ℝ)/100*q≤(univ.filter (fun i => g i v∈Z i)).card)).card:ℝ)≤B) :
    let e := fun (i : Fin q) (x : X) => 1-((ρ x).matrix*E i (g i (f x))).trace.re
    (∑ y, score p hp ρ (cell s f y)) -
      (((Real.log 2/3)*(200*B)+(Module.finrank K V:ℝ)*(ω+Real.log 2))*mass p s +
        (Module.finrank K V:ℝ)*(3*L/q)*(∑ i, ∑ x ∈ s, p x*e i x)) ≤ score p hp ρ s := by
  let w := prob p s f
  let child := fun v => posterior p hp ρ (cell s f v)
  let l (i : Fin q) (v : V) := 1-((child v).matrix*E i (g i v)).trace.re
  let e (i : Fin q) (x : X) := 1-((ρ x).matrix*E i (g i (f x))).trace.re
  have info := TreeRecovery.ensemble_information hq w (prob_pos p hp s f) (prob_sum p s f h) child g E h₀ h₁
    L B H ω hL hpos hB hH hω smallH pack hc
  dsimp only at info
  rw [show DensityMatrix.mixture w (prob_pos p hp s f) (prob_sum p s f h) child = posterior p hp ρ s from
    average_children p hp ρ s f h] at info
  have scaled := mul_le_mul_of_nonneg_left info h.le
  have sumerr : mass p s*(∑ v, w v*(∑ i, l i v)) = ∑ i, ∑ x ∈ s, p x*e i x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have same := posterior_test_error p hp ρ s f (g i) (E i) h
    rw [Finset.mul_sum] at same
    exact same
  have chain := score_chain p hp ρ s f h
  change score p hp ρ s - (∑ y, score p hp ρ (cell s f y)) =
    mass p s*((posterior p hp ρ s).vonNeumann-(∑ v, w v*(child v).vonNeumann)-shannon w/3) at chain
  dsimp only
  change (∑ y, score p hp ρ (cell s f y)) - (_*mass p s+_*(_ : ℝ)*(∑ i, ∑ x ∈ s, p x*e i x)) ≤ _
  rw [← sumerr]
  change mass p s * (-((Real.log 2/3)*(200*B)) - (Module.finrank K V:ℝ) *
    (ω+Real.log 2+(3*L/q)*(∑ v, w v*∑ i,l i v))) ≤ _ at scaled
  linarith only [chain,scaled]

end Nonadditivity.BlockRecovery
