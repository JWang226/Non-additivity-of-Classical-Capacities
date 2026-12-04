import CapacityGap.TreeNodes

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

variable {K V d : Type*} [Fintype V] [DecidableEq V]
    [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] in
/-- At a block node, conditioning the original word states on block labels
preserves each measured row's total Born error. -/
theorem posterior_test_error (p : X → ℝ) (hp : ∀ x,0≤p x) (ρ : X → DensityMatrix d)
    (s : Finset X) (f : X → V) (g : V → K) (E : K → Matrix d d ℂ) (h : 0<mass p s) :
    mass p s * (∑ v, prob p s f v * (1-((posterior p hp ρ (cell s f v)).matrix*E (g v)).trace.re)) =
        ∑ x ∈ s, p x*(1-((ρ x).matrix*E (g (f x))).trace.re) :=
  TreeNodes.weighted_error p hp ρ s f (fun v => E (g v)) h


end Nonadditivity.BlockRecovery
