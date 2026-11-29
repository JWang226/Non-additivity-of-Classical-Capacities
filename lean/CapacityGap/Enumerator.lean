import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! # Hamming weight enumerators with two disjoint information sets

In the moment expansion, rows lie in a code of length `2*b` over `𝔽_p`.
Restriction to either of two disjoint coordinate bases parametrizes the code.
We construct the two information sets using opposite echelon orders. The
weighted counting argument also applies to nonlinear codes with these bijections.
-/

namespace Nonadditivity.Enumerator

open scoped BigOperators

variable {ι α M : Type*} [Fintype ι] [Fintype α] [Fintype M]

omit [Fintype ι] in
private theorem sum_on_information_set (c : M → ι → α) (A : Finset ι)
    (hA : Function.Bijective (fun m (i : A) => c m i)) (g : α → ℝ) :
    (∑ m, (∏ i ∈ A, g (c m i)) ^ 2) = (∑ a, g a ^ 2) ^ A.card := by
  classical
  let e : M ≃ (A → α) := Equiv.ofBijective _ hA
  calc
    _ = ∑ m, ∏ i : A, g ((e m) i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.prod_pow]
      congr 1
      exact (Finset.prod_coe_sort A (f := fun i => g (c m i))).symm
    _ = ∑ x : A → α, ∏ i : A, g (x i) ^ 2 :=
      e.sum_comp (fun x : A → α => ∏ i : A, g (x i) ^ 2)
    _ = ∏ _i : A, ∑ a, g a ^ 2 := (Fintype.prod_sum (fun (_ : A) (a : α) => g a ^ 2)).symm
    _ = _ := by simp

/-- Weighted count when two disjoint information sets of the same size exist. -/
theorem two_information_sets (c : M → ι → α) (A B : Finset ι) (hdis : Disjoint A B)
    (hcard : A.card = B.card)
    (hA : Function.Bijective (fun m (i : A) => c m i))
    (hB : Function.Bijective (fun m (i : B) => c m i))
    (g : α → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) :
    (∑ m, ∏ i, g (c m i)) ≤ (∑ a, g a ^ 2) ^ A.card := by
  classical
  let f (I : Finset ι) (m : M) := ∏ i ∈ I, g (c m i)
  have hdrop (m : M) : (∏ i, g (c m i)) ≤ f A m * f B m := by
    change _ ≤ (∏ i ∈ A, g (c m i)) * ∏ i ∈ B, g (c m i)
    rw [← Finset.prod_union hdis]
    exact Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
      (fun i _ => hg0 _) (fun i _ _ => hg1 _)
  refine (Finset.sum_le_sum (fun m _ => hdrop m)).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f A) (f B)
  have h₁ := sum_on_information_set c A hA g
  have h₂ := sum_on_information_set c B hB g
  change (∑ m, f A m ^ 2) = _ at h₁
  change (∑ m, f B m ^ 2) = _ at h₂
  rw [h₁, h₂, ← hcard, ← sq] at hcs
  exact le_of_sq_le_sq hcs (by positivity)

/-- Hamming weight enumerator of the rows of a length-`2*b` moment word.
Every codeword is counted once, including the zero word when present. -/
theorem hamming_weight_enumerator {b : ℕ} [Zero α] [DecidableEq α]
    (c : M → Fin (2 * b) → α) (A B : Finset (Fin (2 * b))) (hdis : Disjoint A B)
    (hcard : A.card = B.card)
    (hA : Function.Bijective (fun m (i : A) => c m i))
    (hB : Function.Bijective (fun m (i : B) => c m i))
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ m, z ^ (Finset.univ.filter (fun i => c m i ≠ 0)).card) ≤
      (1 + ((Fintype.card α : ℝ) - 1) * z ^ 2) ^ b := by
  classical
  let g (x : α) : ℝ := if x = 0 then 1 else z
  have hg0 (x : α) : 0 ≤ g x := by dsimp [g]; split <;> positivity
  have hg1 (x : α) : g x ≤ 1 := by dsimp [g]; split <;> simp_all
  have hpow (m : M) : (∏ i, g (c m i)) = z ^ (Finset.univ.filter (fun i => c m i ≠ 0)).card := by
    rw [← Finset.prod_const]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    simp [g]
  have hsum : (∑ x : α, g x ^ 2) = 1 + ((Fintype.card α : ℝ) - 1) * z ^ 2 := by
    calc
      _ = ∑ x : α, (z ^ 2 + if x = 0 then 1 - z ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp_all [g]
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have hbound := two_information_sets c A B hdis hcard hA hB g hg0 hg1
  simp_rw [hpow, hsum] at hbound
  refine hbound.trans (pow_le_pow_right₀ ?_ ?_)
  · have hpos : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
    nlinarith [sq_nonneg z, mul_nonneg (sub_nonneg.mpr hpos) (sq_nonneg z)]
  · have hsize := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin, ← hcard] at hsize
    omega

section Isotropic
noncomputable section

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

/-- Coefficients of the alternating form in an ordered moment word. -/
def wordFormMatrix (ι K : Type*) [LinearOrder ι] [Field K] : Matrix ι ι K :=
  Matrix.of (fun i j => if i < j then 1 else if j < i then -1 else 0)

/-- The matrix pairing is the ordered alternating phase in the Weyl trace expansion. -/
theorem wordFormMatrix_eval (x y : ι → K) :
    (wordFormMatrix ι K).toBilin' x y =
      ∑ i, ∑ j, if i < j then x i * y j - x j * y i else 0 := by
  classical
  have hentry (i j : ι) : x i * wordFormMatrix ι K i j * y j =
      (if i < j then x i * y j else 0) - (if j < i then x i * y j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [wordFormMatrix, h, not_lt_of_gt h]
    · simp [wordFormMatrix]
    · simp [wordFormMatrix, h, not_lt_of_gt h]
  have hflip : (∑ i, ∑ j, if j < i then x i * y j else 0) =
      ∑ i, ∑ j, if i < j then x j * y i else 0 := Finset.sum_comm
  simp_rw [Matrix.toBilin'_apply, hentry, Finset.sum_sub_distrib]
  rw [hflip, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)

/-- On zero-sum words the alternating form agrees with its unit triangular
rank-one perturbation. The same argument applies after restricting to any
ordered set of coordinates. -/
theorem isotropic_word_dimension (M : Submodule K (ι → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix ι K).toBilin' x y = 0) :
    2 * Module.finrank K M ≤ Fintype.card ι := by
  classical
  let ones : Matrix ι ι K := Matrix.of fun _ _ => 1
  let B := wordFormMatrix ι K + ones
  have htri : B.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    simp [B, wordFormMatrix, ones, hij, not_lt_of_gt hij]
  have hdet : B.det = 1 := by
    rw [Matrix.det_of_upperTriangular htri]
    simp [B, ones, wordFormMatrix]
  have hnd : B.toBilin'.Nondegenerate := Matrix.nondegenerate_toBilin'_iff.mpr
    (Matrix.nondegenerate_iff_det_ne_zero.mpr (hdet ▸ one_ne_zero))
  have horth : M ≤ B.toBilin'.orthogonal M := by
    intro x hx y hy
    change B.toBilin' y x = 0
    have hone : ones.toBilin' y x = 0 := by
      simp [Matrix.toBilin'_apply, ones, ← Finset.mul_sum, hclosed x hx]
    simp [B, hisotropic y hy x hx, hone]
  have hb := Submodule.finrank_mono horth
  rw [LinearMap.BilinForm.finrank_orthogonal hnd, Module.finrank_pi] at hb
  omega

/-- The possible leading positions of a nonzero codeword. -/
private def pivotPositions (M : Submodule K (ι → K)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∃ x : M, x.val i ≠ 0 ∧ ∀ j < i, x.val j = 0)

private theorem mem_pivotPositions (M : Submodule K (ι → K)) (i : ι) :
    i ∈ pivotPositions M ↔ ∃ x : M, x.val i ≠ 0 ∧ ∀ j < i, x.val j = 0 := by
  classical simp [pivotPositions]

private def pivotRestriction (M : Submodule K (ι → K)) : M →ₗ[K] (pivotPositions M → K) where
  toFun x i := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pivotRestriction_bijective (M : Submodule K (ι → K)) :
    Function.Bijective (pivotRestriction M) := by
  classical
  have inj : Function.Injective (pivotRestriction M) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hx'
    have hne : (Finset.univ.filter (fun i => x.val i ≠ 0)).Nonempty := by
      by_contra! h
      apply hx'
      ext i
      by_contra bad
      exact (Finset.notMem_empty i) (h ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩))
    let s := Finset.univ.filter (fun i => x.val i ≠ 0)
    let i := s.min' hne
    have hi : x.val i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
    have hmin : ∀ j < i, x.val j = 0 := by
      intro j hj
      by_contra hn
      exact hj.not_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    have hmem := (mem_pivotPositions M i).mpr ⟨x, hi, hmin⟩
    exact hi (congrFun hx ⟨i, hmem⟩)
  let A := pivotPositions M
  have each (i : A) := (mem_pivotPositions M i.val).mp i.property
  choose v hv0 hvprev using each
  let P : Matrix A A K := Matrix.of (fun i j => (v i).val j)
  have htri : P.BlockTriangular id := by
    intro i j hji
    exact hvprev i j hji
  have hdet : P.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hv0 i
  have hlin : LinearIndependent K v :=
    LinearIndependent.of_comp (pivotRestriction M) (Matrix.linearIndependent_rows_of_det_ne_zero hdet)
  have hdim : Module.finrank K M = Module.finrank K (A → K) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    rw [Module.finrank_pi]
    exact hlin.fintype_card_le_finrank
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp inj⟩

/-- Independent coordinate functionals of a subspace give an information set
whose size is its dimension. -/
theorem information_set (M : Submodule K (ι → K)) :
    ∃ A : Finset ι, A.card = Module.finrank K M ∧
      Function.Bijective (fun (x : M) (i : A) => x.val i) := by
  classical
  let e := LinearEquiv.ofBijective _ (pivotRestriction_bijective M)
  exact ⟨pivotPositions M, by simpa [Module.finrank_pi] using e.finrank_eq.symm,
    pivotRestriction_bijective M⟩

/-- The rank-one correction to the signed word matrix is unit upper triangular. -/
private def wordUpper (ι K : Type*) [LinearOrder ι] [Field K] : Matrix ι ι K :=
  wordFormMatrix ι K + Matrix.of (fun _ _ => 1)

private theorem wordUpper_vanishes (x y : ι → K) (hy : ∑ i, y i = 0)
    (hxy : (wordFormMatrix ι K).toBilin' x y = 0) :
    (wordUpper ι K).toBilin' x y = 0 := by
  have hone : (Matrix.of (fun (_ _ : ι) => (1 : K))).toBilin' x y = 0 := by
    simp [Matrix.toBilin'_apply, ← Finset.mul_sum, hy]
  simp [wordUpper, hxy, hone]

private theorem disjoint_pivots (M : Submodule K (ι → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix ι K).toBilin' x y = 0) :
    Disjoint (pivotPositions M) (pivotPositions (ι := ιᵒᵈ) M) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro s hs ht
  obtain ⟨x, hx, hbefore⟩ := (mem_pivotPositions M s).mp hs
  obtain ⟨y, hy, hafter⟩ := (mem_pivotPositions (ι := ιᵒᵈ) M s).mp ht
  have lower {i j : ι} (hji : j < i) : wordUpper ι K i j = 0 := by
    simp [wordUpper, wordFormMatrix, hji, not_lt_of_gt hji]
  have term (i j : ι) : x.val i * wordUpper ι K i j * y.val j =
      if i = s then if j = s then x.val s * y.val s else 0 else 0 := by
    rcases lt_trichotomy i s with hi | rfl | hi
    · simp [hbefore i hi, hi.ne]
    · rcases lt_trichotomy j i with hj | rfl | hj
      · simp [lower hj, hj.ne]
      · simp [wordUpper, wordFormMatrix]
      · simp [hafter j hj, hj.ne']
    · by_cases hj : s < j
      · simp [hi.ne', hafter j hj]
      · simp [hi.ne', lower (lt_of_le_of_lt (le_of_not_gt hj) hi)]
  have hxy := wordUpper_vanishes x.val y.val (hclosed _ y.property)
    (hisotropic _ x.property _ y.property)
  simp_rw [Matrix.toBilin'_apply, term] at hxy
  simp [hx, hy] at hxy

/-- Two disjoint information sets exist for every isotropic zero-sum row
space of the word form. The left-to-right and right-to-left pivot sets
provide them simultaneously. -/
theorem isotropic_word_information_sets (M : Submodule K (ι → K))
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M, (wordFormMatrix ι K).toBilin' x y = 0) :
    ∃ A B : Finset ι, Disjoint A B ∧ A.card = B.card ∧
      Function.Bijective (fun (m : M) (i : A) => m.val i) ∧
      Function.Bijective (fun (m : M) (i : B) => m.val i) := by
  let A := pivotPositions M
  let B := pivotPositions (ι := ιᵒᵈ) M
  have ea := LinearEquiv.ofBijective (pivotRestriction M) (pivotRestriction_bijective M)
  have eb := LinearEquiv.ofBijective (pivotRestriction (ι := ιᵒᵈ) M)
    (pivotRestriction_bijective (ι := ιᵒᵈ) M)
  have hcard : A.card = B.card := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using ea.finrank_eq.symm.trans eb.finrank_eq
  exact ⟨A, B, disjoint_pivots M hclosed hisotropic, hcard, pivotRestriction_bijective M,
    pivotRestriction_bijective (ι := ιᵒᵈ) M⟩

/-- The isotropic row enumerator used to bound the averaged even moment.
The zero-sum and alternating-form hypotheses hold on the surviving words. -/
theorem isotropic_word_enumerator {b : ℕ} [Fintype K] [DecidableEq K]
    (M : Submodule K (Fin (2 * b) → K)) [Fintype M]
    (hclosed : ∀ x ∈ M, ∑ i, x i = 0)
    (hisotropic : ∀ x ∈ M, ∀ y ∈ M,
      (∑ i, ∑ j, if i < j then x i * y j - x j * y i else 0) = 0)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ x : M, z ^ (Finset.univ.filter (fun i => x.val i ≠ 0)).card) ≤
      (1 + ((Fintype.card K : ℝ) - 1) * z ^ 2) ^ b := by
  obtain ⟨A, B, hdis, hcard, hA, hB⟩ := isotropic_word_information_sets M hclosed
    (fun x hx y hy => (wordFormMatrix_eval x y).trans (hisotropic x hx y hy))
  exact hamming_weight_enumerator (fun (x : M) i => x.val i) A B hdis hcard hA hB z hz0 hz1

end
end Isotropic
end Nonadditivity.Enumerator
