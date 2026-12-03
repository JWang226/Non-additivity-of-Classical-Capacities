import CapacityGap.BlockCoordinates
import CapacityGap.NonadditiveFormRestriction

/-! Zero extension of the retained primal Weyl coordinates in a principal subform. -/

noncomputable section
namespace Nonadditivity.NonadditiveRestriction

open Finset
open scoped Classical Matrix

variable {K : Type*} [Field K] {m M : ℕ}

/-- Put the old word on the chosen axes and zero on every other axis. -/
def pad (e : Fin m ↪ Fin M) : (Fin m → K) →ₗ[K] (Fin M → K) where
  toFun x := ∑ i, x i • Pi.single (e i) 1
  map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.smul_sum, smul_smul]

@[simp] theorem pad_at (e : Fin m ↪ Fin M) (x : Fin m → K) (i : Fin m) :
    pad e x (e i) = x i := by
  simp [pad, Finset.sum_apply, Pi.single_apply, mul_ite]

theorem pad_outside (e : Fin m ↪ Fin M) (x : Fin m → K) (j : Fin M) (out : j ∉ Set.range e) :
    pad e x j = 0 := by
  have ne (i : Fin m) : e i ≠ j := fun eq => out ⟨i,eq⟩
  simp [pad, Finset.sum_apply, ne]

theorem pad_injective (e : Fin m ↪ Fin M) : Function.Injective (pad (K := K) e) := by
  intro x y eq
  exact funext fun i => by simpa only [pad_at] using congrFun eq (e i)

theorem pad_retained (e : Fin m ↪ Fin M) (b : Fin M → Bool) (v : Fin m → K) :
    (∀ j, pad e v j ≠ 0 → b j = true) ↔ ∀ i, v i ≠ 0 → b (e i) = true := by
  constructor
  · intro h i nz
    exact h _ ((pad_at e v i).trans_ne nz)
  · intro h j nz
    by_cases mem : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := mem
      exact h i (by simpa only [pad_at] using nz)
    · exact (nz (pad_outside e v j mem)).elim

/-- The embedded word has exactly its original Hamming weight. -/
theorem pad_weight [DecidableEq K] (e : Fin m ↪ Fin M) (v : Fin m → K) :
    (univ.filter (fun j => pad e v j ≠ 0)).card = (univ.filter (fun i => v i ≠ 0)).card := by
  have support : univ.filter (fun j => pad e v j ≠ 0) = (univ.filter (fun i => v i ≠ 0)).map e := by
    ext j
    by_cases mem : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := mem
      simp [pad_at]
    · have absent : ∀ i, e i ≠ j := fun i eq => mem ⟨i,eq⟩
      simp [pad_outside e v j mem, absent]
  rw [support, card_map]

theorem form_pad (e : Fin m ↪ Fin M) (J : Matrix (Fin M) (Fin M) K) (x y : Fin m → K) :
    J.toBilin' (pad e x) (pad e y) = (J.submatrix e e).toBilin' x y := by
  change J.toBilin' (∑ i, x i • Pi.single (e i) 1) (∑ i, y i • Pi.single (e i) 1) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.toBilin'_single, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.submatrix_apply]
  ring

/-- Apply the same inclusion separately in every use of the channel. -/
def blockEmbedding (e : Fin m ↪ Fin M) (n : ℕ) : Fin (n*m) ↪ Fin (n*M) :=
  finProdFinEquiv.symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin n)).prodMap e).trans finProdFinEquiv.toEmbedding)

@[simp] theorem blockEmbedding_at (e : Fin m ↪ Fin M) {n : ℕ} (j : Fin n) (i : Fin m) :
    blockEmbedding e n (finProdFinEquiv (j,i)) = finProdFinEquiv (j,e i) := by
  simp [blockEmbedding]

variable {p : ℕ} [Fact p.Prime]

theorem blocks_pad (e : Fin m ↪ Fin M) (n : ℕ) (x : Fin (n*m) → ZMod p) (j : Fin n) :
    BlockCoordinates.blocks n M (pad (blockEmbedding e n) x) j =
      pad e (BlockCoordinates.blocks n m x j) := by
  funext k
  by_cases mem : k ∈ Set.range e
  · obtain ⟨i,rfl⟩ := mem
    change pad (blockEmbedding e n) x (finProdFinEquiv (j,e i)) = _
    rw [← blockEmbedding_at, pad_at, pad_at]
    rfl
  · have outside : finProdFinEquiv (j,k) ∉ Set.range (blockEmbedding e n) := by
      rintro ⟨u,eq⟩
      obtain ⟨⟨b,i⟩,rfl⟩ := finProdFinEquiv.surjective u
      rw [blockEmbedding_at] at eq
      exact mem ⟨i, congrArg Prod.snd (finProdFinEquiv.injective eq)⟩
    exact (pad_outside _ x _ outside).trans (pad_outside _ _ _ mem).symm

/-- Compatibility of the principal subform holds for the direct sums at
every tensor power. -/
theorem block_form_pad (e : Fin m ↪o Fin M)
    (J : RandomForm.UpperPairs (Fin M) → ZMod p) (n : ℕ) (x y : Fin (n*m) → ZMod p) :
    BlockCoordinates.form n (ChartCore.matrix J).toBilin'
      (pad (blockEmbedding e.toEmbedding n) x) (pad (blockEmbedding e.toEmbedding n) y) =
    BlockCoordinates.form n (ChartCore.matrix (NonadditiveForm.restrict e J)).toBilin' x y := by
  rw [BlockCoordinates.form_apply, BlockCoordinates.form_apply]
  simp_rw [blocks_pad, form_pad, NonadditiveForm.matrix_restrict]
  rfl

end Nonadditivity.NonadditiveRestriction
