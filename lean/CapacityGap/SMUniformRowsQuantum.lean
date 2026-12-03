import CapacityGap.SMUniformRowsSampling
import CapacityGap.Bell

/-! Single-row entropy and test costs for the uniform posterior on a prefix fiber. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B : ℕ}

omit [Fintype X] in
theorem uniform_nonneg (s : Finset X) (x : X) : 0 ≤ Bell.uniformOn s x := by
  unfold Bell.uniformOn
  split <;> positivity

theorem uniform_average (s : Finset X) (g : X → ℝ) :
    (∑ x, Bell.uniformOn s x * g x) = (∑ x ∈ s, g x) / s.card := by
  simp [Bell.uniformOn, ite_mul, inv_mul_eq_div, ← Finset.sum_div]

omit [Fintype X] [DecidableEq X] in
private theorem counting_mass (s : Finset X) : TreeBudget.mass (fun _ => (1 : ℝ)) s = s.card := by
  simp [TreeBudget.mass]

/-- The Holevo information times the number of words in a prefix fiber. -/
def fiberInformation (ρ : X → DensityMatrix d) (s : Finset X) : ℝ :=
  s.card * (posterior (fun _ => 1) (fun _ => zero_le_one) ρ s).vonNeumann -
    ∑ x ∈ s, (ρ x).vonNeumann

private theorem uniform_posterior (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    posterior (fun _ => 1) (fun _ => zero_le_one) ρ s =
      DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ := by
  apply DensityMatrix.ext
  have h : 0 < TreeBudget.mass (fun _ => (1 : ℝ)) s := by
    rw [counting_mass]
    exact_mod_cast hs.card_pos
  simp only [posterior, dif_pos h, DensityMatrix.mixture_matrix]
  simp only [counting_mass, one_div]
  rw [Finset.sum_coe_sort s (fun x => (((s.card : ℝ)⁻¹ : ℝ) : ℂ) • (ρ x).matrix)]
  simp [Bell.uniformOn, apply_ite Complex.ofReal, ite_smul]

theorem fiberInformation_uniform (ρ : X → DensityMatrix d) (s : Finset X) (hs : s.Nonempty) :
    fiberInformation ρ s = s.card *
      ((DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
      - ∑ x, Bell.uniformOn s x * (ρ x).vonNeumann) := by
  rw [fiberInformation, uniform_posterior ρ s hs, uniform_average]
  field_simp [show (s.card : ℝ) ≠ 0 by exact_mod_cast hs.card_pos.ne']

theorem fiberInformation_nonneg (ρ : X → DensityMatrix d) (s : Finset X) :
    0 ≤ fiberInformation ρ s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [fiberInformation]
  · rw [fiberInformation_uniform ρ s hs]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
      (EntropyMixtures.densityMatrix_mixture_entropy_concave _ _ _ _))

omit [Fintype Y] [AddCommGroup Y] in
private theorem answerMass_uniform (s : Finset X) (f : X → Y) (y : Y) :
    PosteriorLists.answerMass (Bell.uniformOn s) f y = prob (fun _ => 1) s f y := by
  unfold PosteriorLists.answerMass prob
  simp only [counting_mass]
  have h := uniform_average s (fun x => if f x = y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  simp [cell]

omit [AddCommGroup Y] in
/-- Step 1 applies at each sufficiently large posterior fiber. We bound the
mass discarded at a smaller fiber by its cardinality threshold. -/
theorem fiber_entropy {f : Fin q → X → Y} (hp : 1 < p) (hB : 0 < B)
    (recovers : NonadditiveList.Recovers f p B) (s : Finset X) :
    (828 / 1000 : ℝ)*Real.log p * q * ((s.card : ℝ) - 100*B)
      ≤ (s.card : ℝ) * ∑ i, shannon (prob (fun _ => 1) s (f i)) := by
  have logpos : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.le)
  by_cases large : 100 * B ≤ s.card
  · have hreal : (100 : ℝ) * B ≤ s.card := by exact_mod_cast large
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    have bound (x : X) : Bell.uniformOn s x ≤ 1/(100*(B : ℝ)) := by
      unfold Bell.uniformOn
      split
      · rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) hreal
      · positivity
    have mean := NonadditiveList.mean_answer_entropy hp hB f recovers (Bell.uniformOn s)
      (uniform_nonneg s) (Bell.uniform_sums_one s hs) bound
    simp_rw [answerMass_uniform] at mean
    change _ ≤ ∑ i, shannon (prob (fun _ => 1) s (f i)) at mean
    have scaled := mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg (α:=ℝ) s.card)
    nlinarith only [scaled, mul_nonneg (show 0 ≤ (828 / 1000 : ℝ)*Real.log p*q by positivity)
      (show 0 ≤ (100 : ℝ)*B by positivity)]
  · have hsize : (s.card : ℝ) ≤ 100*B := by exact_mod_cast Nat.le_of_not_ge large
    apply (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsize)).trans
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    · apply mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg _)
      intro i _
      exact shannon_nonneg _ (prob_pos _ (fun _ => zero_le_one) _ _) (prob_sum _ _ _ (by
        rw [counting_mass]
        exact_mod_cast hs.card_pos))

omit [Fintype X] [DecidableEq X] in
/-- A single row tested on the memory of this posterior fiber. Weighting by
the fiber size gives exactly the sum of the wordwise Born rejection errors. -/
theorem tested_fiber (ρ : X → DensityMatrix d) (s : Finset X) (f : X → Y)
    (E : Y → Matrix d d ℂ) (lo : ∀ y, 0 ≤ E y) (hi : ∀ y, E y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (pack : ∑ y, E y ≤ H • (1 : Matrix d d ℂ)) :
    (s.card : ℝ) * (shannon (prob (fun _ => 1) s f) - Real.log H - Real.log 2)
      - Real.log (Fintype.card Y) * (∑ x ∈ s, (1-((ρ x).matrix*E (f x)).trace.re))
      ≤ fiberInformation ρ s - ∑ y, fiberInformation ρ (cell s f y) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [fiberInformation, cell]
  have masspos : 0 < TreeBudget.mass (fun _ => (1 : ℝ)) s := by
    rw [counting_mass]
    exact_mod_cast hs.card_pos
  have node := NodeEntropy.one_node _ (prob_pos _ (fun _ => zero_le_one) s f)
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
    simp only [counting_mass]
  simp only [counting_mass, one_mul, Finset.sum_sub_distrib] at he
  simp only [counting_mass] at children scaled
  simp only [fiberInformation, Finset.sum_sub_distrib, cell_sum]
  linarith only [scaled,children,congrArg (· * Real.log (Fintype.card Y)) he]

end Nonadditivity.SMUniformRows
