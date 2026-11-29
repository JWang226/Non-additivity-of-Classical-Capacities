import Nonadditivity.AdjointPurity
import Nonadditivity.EntropyProducts
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Two-copy moments for arbitrary block inputs

The first identity is the trace calculation in the proof of the uniform Weyl
moment estimate. The product identity regroups the two copies coordinatewise.
The input can be entangled across the blocks. -/

noncomputable section

open scoped Matrix Kronecker BigOperators ComplexConjugate

namespace Nonadditivity.Moment

variable {V d : Type*} [Fintype V] [Fintype d]

/-- The weighted squared Weyl coefficients are a two-copy expectation. -/
theorem twoCopy_identity (w : V → ℝ) (W : V → Matrix d d ℂ)
    (ρ : Matrix d d ℂ) (hρ : ρ.IsHermitian) :
    (∑ v, w v * Complex.normSq (ρ * W v).trace) =
      ((ρ ⊗ₖ ρ) * (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ))).trace.re := by
  have adj (A : Matrix d d ℂ) : (ρ * Aᴴ).trace = conj (ρ * A).trace := by
    change (ρ * Aᴴ).trace = star (ρ * A).trace
    rw [Matrix.trace_mul_comm, ← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, hρ.eq]
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.trace_sum,
    Matrix.trace_smul, Matrix.trace_kronecker, adj, Complex.mul_conj, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]

omit [Fintype d] in
/-- Opposite Weyl labels are adjoints. Any even real weight therefore gives a
Hermitian doubled operator, as required by the norm bound. -/
theorem doubled_isHermitian [AddGroup V] (w : V → ℝ) (W : V → Matrix d d ℂ)
    (hw : ∀ v, w (-v) = w v) (hW : ∀ v, W (-v) = (W v)ᴴ) :
    (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ)).IsHermitian := by
  classical
  change (∑ v, (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ))ᴴ = _
  simpa [hw, hW, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker] using
    (Equiv.sum_comp (Equiv.neg V) (fun v => (w v : ℂ) • ((W v) ⊗ₖ (W v)ᴴ)))

/-- The tensor product of one finite matrix for each block, in the function basis. -/
def blockTensor {ι α : Type*} [Fintype ι] (A : ι → Matrix α α ℂ) :
    Matrix (ι → α) (ι → α) ℂ := Matrix.of fun x y => ∏ j, A j (x j) (y j)

/-- In the order with the two complete copies first, the entrywise formula
for a tensor power on paired local factors. -/
def pairedPower {ι α : Type*} [Fintype ι] (B : Matrix (α × α) (α × α) ℂ) :
    Matrix ((ι → α) × (ι → α)) ((ι → α) × (ι → α)) ℂ :=
  Matrix.of fun x y => ∏ j, B (x.1 j, x.2 j) (y.1 j, y.2 j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype d] in
/-- The doubled operator sum is a tensor power up to the regrouping of factors. -/
theorem regroup_twoCopies (w : V → ℝ) (W : V → Matrix d d ℂ) :
    (∑ v : ι → V, (((∏ j, w (v j)) : ℝ) : ℂ) •
      ((blockTensor (fun j => W (v j))) ⊗ₖ (blockTensor (fun j => W (v j)))ᴴ)) =
    pairedPower (ι := ι) (∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)) := by
  classical
  ext x y : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, blockTensor, pairedPower, Matrix.of_apply,
    Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

/-- For any finite block set, a single doubled block operator controls the moment
of any Hermitian matrix on the full tensor product. -/
theorem product_moment (w : V → ℝ) (W : V → Matrix d d ℂ)
    (ρ : Matrix (ι → d) (ι → d) ℂ) (hρ : ρ.IsHermitian) :
    (∑ v : ι → V, (∏ j, w (v j)) *
      Complex.normSq (ρ * blockTensor (fun j => W (v j))).trace) =
    ((ρ ⊗ₖ ρ) * pairedPower (ι := ι) (∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ))).trace.re := by
  rw [← regroup_twoCopies]
  exact twoCopy_identity _ _ ρ hρ


section Norm

open scoped Matrix.Norms.L2Operator ComplexOrder

variable [DecidableEq d]

omit [DecidableEq d] in
private theorem pairedPower_mul (A B : Matrix (d × d) (d × d) ℂ) :
    pairedPower (ι := ι) (A * B) = pairedPower (ι := ι) A * pairedPower (ι := ι) B := by
  classical
  ext x y : 1
  simp only [pairedPower, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum,
    ← Finset.prod_mul_distrib]
  exact (Equiv.arrowProdEquivProdArrow ι (fun _ => d) (fun _ => d)).sum_comp
    (fun z => ∏ j, A (x.1 j, x.2 j) (z.1 j, z.2 j) * B (z.1 j, z.2 j) (y.1 j, y.2 j))

omit [Fintype d] [DecidableEq ι] in
private theorem pairedPower_diagonal (f : d × d → ℂ) :
    pairedPower (ι := ι) (Matrix.diagonal f) =
      Matrix.diagonal (fun x => ∏ j, f (x.1 j, x.2 j)) := by
  classical
  ext x y : 1
  simp only [pairedPower, Matrix.of_apply, Matrix.diagonal_apply, Fintype.prod_ite_zero]
  have heq : (∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j)) ↔ x = y := by
    constructor
    · intro h
      exact Prod.ext (funext fun i => congrArg Prod.fst (h i)) (funext fun i => congrArg Prod.snd (h i))
    · rintro rfl j
      rfl
  simp only [heq]

omit [Fintype d] [DecidableEq ι] in
private theorem pairedPower_one :
    pairedPower (ι := ι) (1 : Matrix (d × d) (d × d) ℂ) = 1 := by
  simp only [← Matrix.diagonal_one, pairedPower_diagonal, Finset.prod_const_one]

omit [Fintype d] [DecidableEq ι] [DecidableEq d] in
private theorem pairedPower_star (A : Matrix (d × d) (d × d) ℂ) :
    pairedPower (ι := ι) (star A) = star (pairedPower (ι := ι) A) := by
  ext x y : 1
  simp [pairedPower, star_prod]

private theorem pairedPower_unitary {U : Matrix (d × d) (d × d) ℂ}
    (hU : U ∈ unitary _) : pairedPower (ι := ι) U ∈ unitary _ := by
  rw [Unitary.mem_iff] at hU ⊢
  simp only [← pairedPower_star, ← pairedPower_mul, hU.1, hU.2, pairedPower_one, and_self]

/-- A Hermitian one-block operator of norm at most C gives the corresponding
C^n bound after regrouping all tensor factors. The matrix norm is the
Euclidean operator norm. -/
theorem pairedPower_opNorm_le (B : Matrix (d × d) (d × d) ℂ) (hB : B.IsHermitian) :
    ‖pairedPower (ι := ι) B‖ ≤ ‖B‖ ^ Fintype.card ι := by
  classical
  let U := (hB.eigenvectorUnitary : Matrix (d × d) (d × d) ℂ)
  let f : d × d → ℂ := RCLike.ofReal ∘ hB.eigenvalues
  have hU : U ∈ unitary _ := hB.eigenvectorUnitary.property
  have hS : B = U * Matrix.diagonal f * star U := by
    simpa only [Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hnorm : ‖B‖ = ‖f‖ := by
    rw [hS, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
      CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal]
  have hV := pairedPower_unitary (ι := ι) hU
  rw [hnorm, hS, pairedPower_mul, pairedPower_mul, pairedPower_star,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV),
    CStarRing.norm_mem_unitary_mul _ hV, pairedPower_diagonal, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg _) _)).2
  intro x
  calc
    ‖∏ j, f (x.1 j, x.2 j)‖ ≤ ∏ _j : ι, ‖f‖ :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_pi_norm _ _))
    _ = _ := by simp

/-- For an arbitrary entangled state on a finite set of blocks, the entire
weighted second moment is bounded by the one-block operator norm raised to the
number of blocks. -/
theorem product_moment_le (w : V → ℝ) (W : V → Matrix d d ℂ)
    (hB : (∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)).IsHermitian)
    (ρ : Matrix (ι → d) (ι → d) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∑ v : ι → V, (∏ j, w (v j)) *
      Complex.normSq (ρ * blockTensor (fun j => W (v j))).trace) ≤
    ‖∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)‖ ^ Fintype.card ι := by
  let B := ∑ u, (w u : ℂ) • ((W u) ⊗ₖ (W u)ᴴ)
  let state : Entropy.DensityMatrix (ι → d) := ⟨ρ, hρ, htr⟩
  rw [product_moment w W ρ hρ.isHermitian]
  refine le_trans ?_ (pairedPower_opNorm_le B hB)
  apply AdjointPurity.state_expectation_re_le_opNorm (state.tensor state)
  change star (pairedPower (ι := ι) B) = pairedPower (ι := ι) B
  rw [← pairedPower_star, show star B = B from hB.eq]

end Norm

end Nonadditivity.Moment
