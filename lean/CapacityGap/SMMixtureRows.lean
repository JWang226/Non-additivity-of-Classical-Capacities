import CapacityGap.Bell
import Nonadditivity.EntropyMixtures
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The mixture-of-uniforms argument in SM Lemma S21. The mixture is on
prefixes of the words ordered by probability. Its mean log size differs
from the entropy by at most the logarithm of a harmonic sum. -/

noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical BigOperators

private theorem cross_entropy {X : Type*} [Fintype X] (w r : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (hr : ∀ x, 0 < r x) (ht : ∑ x, r x ≤ 1) :
    shannon w ≤ ∑ x, w x * (-Real.log (r x)) := by
  have term (x : X) : -(w x * Real.log (w x)) ≤
      w x * (-Real.log (r x)) + (r x - w x) := by
    rcases (hw x).eq_or_lt with hz | hx
    · simp [← hz, (hr x).le]
    · have h := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hr x) hx)) hx.le
      simp only [Real.log_div (hr x).ne' hx.ne', mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h
      linarith
  have h := sum_le_sum (fun x (_ : x ∈ univ) => term x)
  rw [sum_neg_distrib, sum_add_distrib, sum_sub_distrib, hs] at h
  unfold shannon
  linarith

private theorem telescope (z : ℕ → ℝ) {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if i.val ≤ j.val then z j.val - z (j.val+1) else 0) = z i.val - z n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if i.val ≤ j then z j - z (j+1) else 0)]
  rw [← sum_filter]
  have filter : (range n).filter (i.val ≤ ·) = Ico i.val n := by
    ext j
    simp [and_comm]
  rw [filter, sum_Ico_eq_sub _ i.isLt.le, sum_range_sub', sum_range_sub']
  ring

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Decompose a finite law into uniform laws on nonempty sets, with explicit
harmonic overhead in the weighted logarithms of their cardinalities. -/
theorem prefix_mixture (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) :
    ∃ (S : Fin (Fintype.card X) → Finset X) (t : Fin (Fintype.card X) → ℝ),
      (∀ j, (S j).Nonempty) ∧ (∀ j, 0 ≤ t j) ∧ (∑ j, t j = 1) ∧
      (∀ x, w x = ∑ j, t j * Bell.uniformOn (S j) x) ∧
      shannon w ≤ (∑ j, t j * Real.log (S j).card) +
        Real.log (1 + Real.log (Fintype.card X)) := by
  classical
  let n := Fintype.card X
  have hn : 0 < n := Fintype.card_pos
  let idx := (Fintype.equivFin X).symm
  let e : Fin n ≃ X := (Tuple.sort (fun i => -w (idx i))).trans idx
  have order : Antitone (w ∘ e) := by
    intro i j hij
    have h := Tuple.monotone_sort (fun i => -w (idx i)) hij
    change -w (e i) ≤ -w (e j) at h
    exact neg_le_neg_iff.mp h
  let S (j : Fin n) := (Iic j).map e.toEmbedding
  have mem (j : Fin n) (x : X) : x ∈ S j ↔ e.symm x ≤ j := by
    simp [S, mem_map_equiv]
  have card (j : Fin n) : (S j).card = j.val+1 := by simp [S, Fin.card_Iic]
  have nonemptyS (j : Fin n) : (S j).Nonempty := card_pos.mp (by rw [card]; omega)
  let z (j : ℕ) := if h : j < n then w (e ⟨j,h⟩) else 0
  let t (j : Fin n) := ((j.val+1 : ℕ) : ℝ) * (z j.val - z (j.val+1))
  have nonneg (j : Fin n) : 0 ≤ t j := by
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    by_cases h : j.val+1 < n
    · simpa [z,j.isLt,h] using order (show j ≤ (⟨j.val+1,h⟩ : Fin n) from by simp [Fin.le_def])
    · simp [z,j.isLt,h,hw]
  have mix (x : X) : w x = ∑ j, t j * Bell.uniformOn (S j) x := by
    calc
      w x = z (e.symm x).val - z n := by simp [z,(e.symm x).isLt]
      _ = ∑ j : Fin n, if (e.symm x).val ≤ j.val then z j.val - z (j.val+1) else 0 :=
        (telescope z (e.symm x)).symm
      _ = ∑ j, t j * Bell.uniformOn (S j) x := by
        apply sum_congr rfl
        intro j _
        by_cases hi : e.symm x ≤ j
        · simp only [Bell.uniformOn, if_pos ((mem j x).mpr hi), if_pos (Fin.le_def.mp hi), card, t]
          field_simp
        · have hm : x ∉ S j := fun hx => hi ((mem j x).mp hx)
          simp [Bell.uniformOn, hm, show ¬ (e.symm x).val ≤ j.val from hi]
  have total : ∑ j, t j = 1 := calc
    _ = ∑ j, t j * ∑ x, Bell.uniformOn (S j) x := by simp [Bell.uniform_sums_one _ (nonemptyS _)]
    _ = ∑ x, w x := by simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun x _ => (mix x).symm
    _ = 1 := hs
  let rank (x : X) : ℝ := ((e.symm x).val+1 : ℕ)
  let C := 1 + Real.log n
  have rankpos (x : X) : 0 < rank x := by dsimp [rank]; positivity
  have cpos : 0 < C := by
    have h := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    dsimp [C]; linarith
  have harmonic_sum : ∑ x, (rank x)⁻¹ ≤ C := calc
    _ = ∑ j : Fin n, (((j.val+1 : ℕ) : ℝ))⁻¹ := by
      rw [← e.sum_comp (fun x => (rank x)⁻¹)]
      simp [rank]
    _ = (harmonic n : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ((↑(j+1) : ℝ))⁻¹)]
      simp [harmonic]
    _ ≤ C := harmonic_le_one_add_log n
  have subprob : ∑ x, (rank x)⁻¹ / C ≤ 1 := by
    rw [← sum_div]
    exact (div_le_one cpos).mpr harmonic_sum
  have entropy := cross_entropy w (fun x => (rank x)⁻¹ / C) hw hs
    (fun x => div_pos (inv_pos.mpr (rankpos x)) cpos) subprob
  have overhead : shannon w ≤ (∑ x, w x * Real.log (rank x)) + Real.log C := by
    calc
      _ ≤ ∑ x, w x * (-Real.log ((rank x)⁻¹ / C)) := entropy
      _ = _ := by
        simp_rw [Real.log_div (inv_ne_zero (rankpos _).ne') cpos.ne', Real.log_inv]
        simp [neg_sub, mul_add, sub_neg_eq_add, sum_add_distrib, ← sum_mul, hs, add_comm]
  have within (j : Fin n) (x : X) : Bell.uniformOn (S j) x * Real.log (rank x) ≤
      Bell.uniformOn (S j) x * Real.log (S j).card := by
    by_cases hx : x ∈ S j
    · apply mul_le_mul_of_nonneg_left _ (by simp [Bell.uniformOn,hx])
      apply Real.log_le_log (rankpos x)
      rw [card]
      dsimp [rank]
      exact_mod_cast Nat.succ_le_succ (mem j x |>.mp hx)
    · simp [Bell.uniformOn,hx]
  refine ⟨S,t,nonemptyS,nonneg,total,mix,overhead.trans (add_le_add_left ?_ _)⟩
  calc
    _ = ∑ j, t j * ∑ x, Bell.uniformOn (S j) x * Real.log (rank x) := by
      simp_rw [mix, sum_mul, mul_sum, ← mul_assoc]; rw [sum_comm]
    _ ≤ ∑ j, t j * ∑ x, Bell.uniformOn (S j) x * Real.log (S j).card :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => within j x)) (nonneg j)
    _ = _ := by
      simp_rw [← sum_mul, Bell.uniform_sums_one _ (nonemptyS _), one_mul]
      rfl

omit [Fintype X] [Nonempty X] in
/-- Uniform laws on finite sets are nonnegative, including off the support. -/
theorem uniformOn_nonneg (S : Finset X) (x : X) : 0 ≤ Bell.uniformOn S x := by
  unfold Bell.uniformOn
  split <;> positivity

/-- SM, row-query lemma, Step 3. Any bound for uniform subsets, with a cost
linear in the word law, extends to arbitrary words with harmonic overhead.
The information on the right is the ordinary Holevo information in nats. -/
theorem lift_uniform_bound {d : Type*} [Fintype d] [DecidableEq d]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : X → DensityMatrix d) (cost : X → ℝ) (C : ℝ)
    (uniform : ∀ (S : Finset X) (hS : S.Nonempty),
      (32:ℝ)/100 * (Real.log S.card - C) - ∑ x, Bell.uniformOn S x * cost x ≤
        (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
          (Bell.uniform_sums_one S hS) ρ).vonNeumann -
          ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (32:ℝ)/100 * (shannon w - Real.log (1 + Real.log (Fintype.card X)) - C) -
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
  have combined : (∑ j, t j * ((32:ℝ)/100 * (Real.log (S j).card - C) -
      ∑ x, U j x * cost x)) ≤ ∑ j, t j * ((σ j).vonNeumann - ∑ x, U j x * (ρ x).vonNeumann) :=
    sum_le_sum fun j _ => component j
  have main_term : (∑ j, t j * ((32:ℝ)/100 * (Real.log (S j).card - C))) =
      (32:ℝ)/100 * ((∑ j, t j * Real.log (S j).card) - C) := by
    calc
      _ = ∑ j, (32:ℝ)/100 * (t j * Real.log (S j).card - t j * C) := by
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
theorem lift_word_uniform_bound {p b q B : ℕ} [NeZero p]
    {d : Type*} [Fintype d] [DecidableEq d]
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d) (reject : Fin q → (Fin b → ZMod p) → ℝ)
    (uniform : ∀ (S : Finset (Fin b → ZMod p)) (hS : S.Nonempty),
      (32:ℝ)/100 * (Real.log S.card - Real.log (B:ℝ) - Real.log p) -
        ((b:ℝ)*Real.log p/q) * (∑ x, Bell.uniformOn S x * ∑ i, reject i x) ≤
      (DensityMatrix.mixture (Bell.uniformOn S) (uniformOn_nonneg S)
        (Bell.uniform_sums_one S hS) ρ).vonNeumann -
        ∑ x, Bell.uniformOn S x * (ρ x).vonNeumann) :
    (32:ℝ)/100 * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (B:ℝ) - Real.log p) -
        ((b:ℝ)*Real.log p/q) * (∑ i, ∑ x, w x * reject i x) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  let k := (b:ℝ)*Real.log p/q
  have gather (u : (Fin b → ZMod p) → ℝ) :
      (∑ x, u x * (k * ∑ i, reject i x)) = k * (∑ x, u x * ∑ i, reject i x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have lifted := lift_uniform_bound w hw hs ρ (fun x => k * ∑ i, reject i x)
    (Real.log (B:ℝ) + Real.log p) (fun S hS => by
      rw [gather, ← sub_sub]
      exact uniform S hS)
  have alphabet : Real.log (Fintype.card (Fin b → ZMod p)) = b * Real.log p := by
    simp [ZMod.card, Real.log_pow]
  rw [gather, alphabet, ← sub_sub] at lifted
  rw [sum_comm (s := univ) (t := univ) (f := fun i x => w x * reject i x)]
  simpa only [k, Finset.mul_sum] using lifted

end Nonadditivity.SMRows
