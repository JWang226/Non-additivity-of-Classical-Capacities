import CapacityGap.SMMixtureRows
noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
/-- SM, row-query lemma, Step 3. Any bound for uniform subsets, with a cost
linear in the word law, extends to arbitrary words with harmonic overhead.
The information on the right is the ordinary Holevo information in nats. -/
theorem weighted_lift_uniform {d : Type*} [Fintype d] [DecidableEq d]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : X → DensityMatrix d) (cost : X → ℝ) (C : ℝ)
    (uniform : ∀ (S : Finset X) (hS : S.Nonempty),
      (0.424:ℝ) * (Real.log S.card - C) - ∑ x, Bell.uniformOn S x * cost x ≤
        (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
          (Bell.uniform_sums_one S hS) ρ).vonNeumann -
          ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (0.424:ℝ) * (shannon w - Real.log (1 + Real.log (Fintype.card X)) - C) -
      ∑ x, w x * cost x ≤
        (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  obtain ⟨S,t,nonemptyS,nonneg,total,mix,overhead⟩ := prefix_mixture w hw hs
  let U j := Bell.uniformOn (S j)
  let σ j := DensityMatrix.mixture (U j) (uniformOn_nonneg _) (Bell.uniform_sums_one _ (nonemptyS j)) ρ
  have avg (f : X → ℝ) : (∑ j, t j * ∑ x, U j x * f x) = ∑ x, w x * f x := by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_mul, mix x]
  have matrix_eq : (DensityMatrix.mixture w hw hs ρ).matrix = ∑ j, (t j : ℂ) • (σ j).matrix := by
    simp only [σ, DensityMatrix.mixture_matrix, Finset.smul_sum, smul_smul]
    rw [sum_comm (s := univ) (t := univ) (f := fun j x => ((t j : ℂ) * (U j x : ℂ)) • (ρ x).matrix)]
    apply sum_congr rfl
    intro x _
    rw [← sum_smul, mix x, Complex.ofReal_sum]
    simp [U]
  have conc := EntropyMixtures.densityMatrix_entropy_concave _ σ t nonneg total matrix_eq
  have component (j) := mul_le_mul_of_nonneg_left (uniform (S j) (nonemptyS j)) (nonneg j)
  have combined : (∑ j, t j * ((0.424:ℝ) * (Real.log (S j).card - C) -
      ∑ x, U j x * cost x)) ≤ ∑ j, t j * ((σ j).vonNeumann - ∑ x, U j x * (ρ x).vonNeumann) :=
    sum_le_sum fun j _ => component j
  have main_term : (∑ j, t j * ((0.424:ℝ) * (Real.log (S j).card - C))) =
      (0.424:ℝ) * ((∑ j, t j * Real.log (S j).card) - C) := by
    calc
      _ = ∑ j, (0.424:ℝ) * (t j * Real.log (S j).card - t j * C) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul, total, one_mul]
  simp only [mul_sub (t _) (_ * _) (∑ _, _), mul_sub (t _) (σ _).vonNeumann (∑ _, _),
    sum_sub_distrib, main_term, avg] at combined
  linarith

/-- The harmonic loss and the row-error sum written with the alphabet and
normalization of the row-query lemma. Here `reject i x` is the rejection
probability of the true answer in word state `ρ x`. -/
theorem weighted_word_uniform {p b q B : ℕ} [NeZero p]
    {d : Type*} [Fintype d] [DecidableEq d]
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d) (answerCost : ℝ) (reject : Fin q → (Fin b → ZMod p) → ℝ)
    (uniform : ∀ (S : Finset (Fin b → ZMod p)) (hS : S.Nonempty),
      (0.424:ℝ) * (Real.log S.card - Real.log (B:ℝ) - Real.log p) -
        ((b:ℝ)*answerCost/q) * (∑ x, Bell.uniformOn S x * ∑ i, reject i x) ≤
      (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
        (Bell.uniform_sums_one S hS) ρ).vonNeumann -
        ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (0.424:ℝ) * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (B:ℝ) - Real.log p) -
        ((b:ℝ)*answerCost/q) * (∑ i, ∑ x, w x * reject i x) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  let k := (b:ℝ)*answerCost/q
  have gather (u : (Fin b → ZMod p) → ℝ) :
      (∑ x, u x * (k * ∑ i, reject i x)) = k * (∑ x, u x * ∑ i, reject i x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have lifted := weighted_lift_uniform w hw hs ρ (fun x => k * ∑ i, reject i x)
    (Real.log (B:ℝ) + Real.log p) (fun S hS => by
      rw [gather, ← sub_sub]
      exact uniform S hS)
  have alphabet : Real.log (Fintype.card (Fin b → ZMod p)) = b * Real.log p := by
    simp [ZMod.card, Real.log_pow]
  rw [gather, alphabet, ← sub_sub] at lifted
  rw [sum_comm (s := univ) (t := univ) (f := fun i x => w x * reject i x)]
  simpa only [k, Finset.mul_sum] using lifted

end Nonadditivity.SMRows
