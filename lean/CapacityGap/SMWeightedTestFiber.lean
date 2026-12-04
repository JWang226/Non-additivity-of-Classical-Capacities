import CapacityGap.SMWeightedTest
import CapacityGap.SMUniformRowsQuantum
import CapacityGap.TreeNodes
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d]
omit [Fintype X] [DecidableEq X] in
/-- A single row tested on the memory of this posterior fiber. Weighting by
the fiber size gives exactly the sum of the wordwise Born rejection errors. -/
theorem weighted_tested_fiber (ρ : X → DensityMatrix d) (s : Finset X) (f : X → Y)
    (E : Y → Matrix d d ℂ) (lo : ∀ y, 0 ≤ E y) (hi : ∀ y, E y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (pack : ∑ y, E y ≤ H • (1 : Matrix d d ℂ)) :
    (s.card : ℝ) * (shannon (prob (fun _ => 1) s f) - Real.log H - Real.log 2)
      - (Real.log (Fintype.card Y)-Real.log H) * (∑ x ∈ s, (1-((ρ x).matrix*E (f x)).trace.re))
      ≤ fiberInformation ρ s - ∑ y, fiberInformation ρ (cell s f y) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [fiberInformation, cell]
  have masspos : 0 < TreeBudget.mass (fun _ => (1 : ℝ)) s := by
    simp only [TreeBudget.mass,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs.card_pos
  have countMass (u : Finset X) : TreeBudget.mass (fun _ => (1:ℝ)) u = u.card := by simp [TreeBudget.mass]
  have node := WeightedNode.one_node _ (prob_pos _ (fun _ => zero_le_one) s f)
    (prob_sum _ _ _ masspos) (fun y => posterior _ (fun _ => zero_le_one) ρ (cell s f y))
    E lo hi H hH pack
  dsimp only at node
  rw [average_children _ _ _ _ _ masspos] at node
  have scaled := mul_le_mul_of_nonneg_left node masspos.le
  have he := TreeNodes.weighted_error _ (fun _ => zero_le_one) ρ s f E masspos
  have children := show TreeBudget.mass (fun _ => (1 : ℝ)) s *
      (∑ y, prob (fun _ => 1) s f y * (posterior _ (fun _ => zero_le_one) ρ (cell s f y)).vonNeumann)
      = ∑ y, (cell s f y).card * (posterior _ (fun _ => zero_le_one) ρ (cell s f y)).vonNeumann by
    simp only [Finset.mul_sum, ← mul_assoc, weighted_probability _ s f masspos]
    simp only [countMass]
  simp only [countMass, one_mul, Finset.sum_sub_distrib] at he
  simp only [countMass] at children scaled
  simp only [fiberInformation, Finset.sum_sub_distrib, cell_sum]
  linarith only [scaled,children,congrArg (· * (Real.log (Fintype.card Y)-Real.log H)) he]

end Nonadditivity.SMUniformRows
