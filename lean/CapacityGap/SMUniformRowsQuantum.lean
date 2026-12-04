import CapacityGap.PosteriorEntropy
import Nonadditivity.EntropyMixtures
import CapacityGap.Bell

/-! Holevo information of the uniform posterior on a prefix fiber. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]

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

end Nonadditivity.SMUniformRows
