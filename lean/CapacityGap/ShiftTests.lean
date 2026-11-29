import CapacityGap.Flagged
import Mathlib.Analysis.Matrix.Order

/-! The Fourier readout in Proposition 9. -/

noncomputable section
open scoped Matrix Kronecker BigOperators ComplexConjugate ComplexOrder
namespace Nonadditivity.ShiftTests

variable {M R X V G J : Type*} [Fintype M] [Fintype R] [Fintype X] [Fintype V]
    [AddCommGroup X]

/-- The (unnormalized) binary test on the two copies of the memory. -/
def shiftTest (E : X → Matrix M M ℂ) (s : X) : Matrix (M × M) (M × M) ℂ :=
  ∑ x, E (x+s) ⊗ₖ ((E x).map (starRingEnd ℂ))

/-- Its matrix element on a vectorized Fourier coefficient. -/
theorem record_acceptance (C : Matrix M M ℂ) (E : X → Matrix M M ℂ)
    (hE : ∀ x, (E x).IsHermitian) (s : X) :
    (∑ i, star (Flagged.bellAmplitude C i) *
      (shiftTest E s *ᵥ Flagged.bellAmplitude C) i) =
      ∑ x, (Cᴴ * (E (x+s) * C * E x)).trace := by
  classical
  simp only [shiftTest, Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Flagged.bell_displacement, (hE x).eq, Flagged.bell_overlap]

omit [Fintype V] in
/-- Trace orthogonality kills distinct word labels after inserting a spectral
projection from a fresh coordinate. No commutativity of the word algebra is needed. -/
theorem no_cross_terms [Fintype J] [AddCommGroup G] [DecidableEq G]
    (W : G → Matrix R R ℂ) (φ : G → G → ℂ)
    (hmul : ∀ a b, W a * W b = φ a b • W (a+b))
    (hadj : ∀ a, (W a)ᴴ = W (-a)) (htr : ∀ a, a ≠ 0 → (W a).trace = 0)
    (label : V → G) (axis : J → G) (separate : ∀ v w j, -label v + label w + axis j = 0 → v = w)
    (coeff : J → ℂ) (v w : V) (hv : v ≠ w) :
    ((W (label v))ᴴ * W (label w) * (∑ j, coeff j • W (axis j))).trace = 0 := by
  simp only [hadj, hmul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  have hz (j : J) : (W (-label v + label w + axis j)).trace = 0 :=
    htr _ (fun h => hv (separate _ _ j h))
  simp [hz]

omit [Fintype V] [Fintype X] in
/-- The residual Fourier contribution of two word labels and two eigenvalue windows. -/
private theorem residual_term [DecidableEq V] [DecidableEq X] [DecidableEq R]
    (W : V → unitary (Matrix R R ℂ)) (D : X → Matrix R R ℂ) (s : V → X) (r : ℂ)
    (hmove : ∀ w x, (W w : Matrix R R ℂ) * D x = D (x+s w) * W w)
    (hproj : ∀ x y, D x * D y = if x=y then D y else 0)
    (hr : ∀ x, (D x).trace = r)
    (hcross : ∀ v w x, v ≠ w → (((W v : Matrix R R ℂ)ᴴ * W w) * D x).trace = 0)
    (v w : V) (x y : X) :
    (((W v : Matrix R R ℂ)ᴴ * D x * W w) * D y).trace =
      if v=w then if x=y+s w then r else 0 else 0 := by
  have h1 : ((W v : Matrix R R ℂ)ᴴ * D x * W w) * D y =
      (W v : Matrix R R ℂ)ᴴ * (D x * D (y+s w)) * W w := by
    simp only [Matrix.mul_assoc]
    rw [hmove w y]
  rw [h1, hproj]
  by_cases hx : x=y+s w
  · rw [if_pos hx, Matrix.mul_assoc, ← hmove, ← Matrix.mul_assoc]
    by_cases h : v=w
    · subst w
      simp [hr, hx, ← Matrix.star_eq_conjTranspose]
    · simp [h, hcross _ _ _ h]
  · simp [hx]

/-- In the Fourier expansion of the square root of the enlarged state, the
quadratic trace of the local effect is the sum of its commutator-shift tests
on the two-copy memory. Here the spectral projections have ordinary trace r.
Both sides are unnormalized, so subnormalized vectors are allowed. -/
theorem shift_readout [Fintype J] [AddCommGroup G] [DecidableEq G]
    [DecidableEq R] [DecidableEq X]
    (W : G → unitary (Matrix R R ℂ)) (φ : G → G → ℂ)
    (hmul : ∀ a b, (W a : Matrix R R ℂ) * W b = φ a b • (W (a+b) : Matrix R R ℂ))
    (hadj : ∀ a, ((W a : Matrix R R ℂ))ᴴ = W (-a))
    (htr : ∀ a, a ≠ 0 → (W a : Matrix R R ℂ).trace = 0)
    (label : V → G) (axis : J → G) (separate : ∀ v w j, -label v + label w + axis j = 0 → v = w)
    (D : X → Matrix R R ℂ) (c : X → J → ℂ)
    (hD : ∀ x, D x = ∑ j, c x j • (W (axis j) : Matrix R R ℂ))
    (s : V → X) (r : ℂ)
    (hmove : ∀ w x, (W (label w) : Matrix R R ℂ) * D x = D (x+s w) * W (label w))
    (hproj : ∀ x y, D x * D y = if x=y then D y else 0)
    (hr : ∀ x, (D x).trace = r)
    (C : V → Matrix M M ℂ) (E : X → Matrix M M ℂ) (hE : ∀ x, (E x).IsHermitian) :
    let B := ∑ w, C w ⊗ₖ (W (label w) : Matrix R R ℂ)
    let P := ∑ x, E x ⊗ₖ D x
    (Bᴴ * P * B * P).trace = r * ∑ w, ∑ i, star (Flagged.bellAmplitude (C w) i) *
      (shiftTest E (s w) *ᵥ Flagged.bellAmplitude (C w)) i := by
  classical
  dsimp only
  have hcross (v w : V) (x : X) (hv : v ≠ w) :
      (((W (label v) : Matrix R R ℂ)ᴴ * W (label w)) * D x).trace = 0 := by
    rw [hD]
    exact no_cross_terms (fun a => (W a : Matrix R R ℂ)) φ hmul hadj htr label axis
      separate (c x) v w hv
  have traceTerm := residual_term (fun w => W (label w)) D s r hmove hproj hr hcross
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.trace_sum, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    traceTerm, record_acceptance _ E hE]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp [Finset.sum_mul, mul_comm r, Matrix.mul_assoc]

section Packing
open scoped MatrixOrder

private theorem kron_le_left {A B C : Matrix M M ℂ} (h : A ≤ B) (hc : 0 ≤ C) :
    A ⊗ₖ C ≤ B ⊗ₖ C := by
  have hsub : (B-A) ⊗ₖ C = B ⊗ₖ C - A ⊗ₖ C := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [sub_mul]
  rw [Matrix.le_iff, ← hsub]
  exact (Matrix.le_iff.mp h).kronecker (Matrix.nonneg_iff_posSemidef.mp hc)

private theorem kron_le_right {A B C : Matrix M M ℂ} (h : A ≤ B) (hc : 0 ≤ C) :
    C ⊗ₖ A ≤ C ⊗ₖ B := by
  have hsub : C ⊗ₖ (B-A) = C ⊗ₖ B - C ⊗ₖ A := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    simp [mul_sub]
  rw [Matrix.le_iff, ← hsub]
  exact (Matrix.nonneg_iff_posSemidef.mp hc).kronecker (Matrix.le_iff.mp h)

omit [Fintype M] [AddCommGroup X] in
private theorem kron_sum_left (A : X → Matrix M M ℂ) (B : Matrix M M ℂ) :
    (∑ x, A x) ⊗ₖ B = ∑ x, A x ⊗ₖ B := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [Matrix.sum_apply, Finset.sum_mul]

omit [Fintype M] [AddCommGroup X] in
private theorem kron_sum_right (A : Matrix M M ℂ) (B : X → Matrix M M ℂ) :
    A ⊗ₖ (∑ x, B x) = ∑ x, A ⊗ₖ B x := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [Matrix.sum_apply, Finset.mul_sum]

omit [Fintype M] in
private theorem transpose_mono {A B : Matrix M M ℂ} (h : A ≤ B) : Aᵀ ≤ Bᵀ := by
  simpa only [Matrix.transpose_sub] using (Matrix.le_iff.mp h).transpose

/-- If the original effects pack into H times the identity, each of the
new normalized tests is an effect and together they also pack into H I. -/
theorem shift_test_packing [DecidableEq M] (E : X → Matrix M M ℂ) (H : ℝ) (hH : 0 < H)
    (h0 : ∀ x, 0 ≤ E x) (h1 : ∀ x, E x ≤ 1) (hpack : (∑ x, E x) ≤ H • 1) :
    (∀ s, 0 ≤ H⁻¹ • shiftTest E s ∧ H⁻¹ • shiftTest E s ≤ 1) ∧
    (∑ s, H⁻¹ • shiftTest E s) ≤ H • 1 := by
  classical
  have hconj (x : X) : (E x).map (starRingEnd ℂ) = (E x)ᵀ := by
    ext i j : 1
    exact (Matrix.nonneg_iff_posSemidef.mp (h0 x)).isHermitian.apply j i
  have ht (x : X) : (E x)ᵀ ≤ 1 := by simpa only [Matrix.transpose_one] using transpose_mono (h1 x)
  have hat (s : X) : (∑ x, E (x+s)) = ∑ x, E x := Equiv.sum_comp (Equiv.addRight s) E
  have hpos (s : X) : 0 ≤ shiftTest E s := by
    simp only [shiftTest, hconj]
    exact Finset.sum_nonneg fun x _ => ((Matrix.nonneg_iff_posSemidef.mp (h0 (x+s))).kronecker
      (Matrix.nonneg_iff_posSemidef.mp (h0 x)).transpose).nonneg
  have hone (s : X) : shiftTest E s ≤ H • 1 := by
    calc
      _ = ∑ x, E (x+s) ⊗ₖ (E x)ᵀ := by simp only [shiftTest, hconj]
      _ ≤ ∑ x, E (x+s) ⊗ₖ (1 : Matrix M M ℂ) :=
        Finset.sum_le_sum (fun x _ => kron_le_right (ht x) (h0 (x+s)))
      _ = (∑ x, E x) ⊗ₖ (1 : Matrix M M ℂ) := by rw [← kron_sum_left, hat]
      _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ 1 := kron_le_left hpack Matrix.PosSemidef.one.nonneg
      _ = H • 1 := by rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
  constructor
  · intro s
    exact ⟨smul_nonneg (inv_nonneg.mpr hH.le) (hpos s), by
      simpa [smul_smul, hH.ne'] using smul_le_smul_of_nonneg_left (hone s) (inv_nonneg.mpr hH.le)⟩
  · have htsum : (∑ x, (E x)ᵀ) ≤ H • 1 := by
      simpa only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_one] using transpose_mono hpack
    have htspos : 0 ≤ ∑ x, (E x)ᵀ := Finset.sum_nonneg fun x _ => (Matrix.nonneg_iff_posSemidef.mp (h0 x)).transpose.nonneg
    have hsum : (∑ s, shiftTest E s) = (∑ x, E x) ⊗ₖ (∑ x, (E x)ᵀ) := by
      simp only [shiftTest, hconj]
      rw [Finset.sum_comm, kron_sum_right]
      apply Finset.sum_congr rfl
      intro x _
      rw [← kron_sum_left]
      exact congrArg (· ⊗ₖ (E x)ᵀ) (Equiv.sum_comp (Equiv.addLeft x) E)
    have both : (∑ s, shiftTest E s) ≤ H • (H • (1 : Matrix (M × M) (M × M) ℂ)) := by
      rw [hsum]
      calc
        _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ (∑ x, (E x)ᵀ) := kron_le_left hpack htspos
        _ ≤ (H • (1 : Matrix M M ℂ)) ⊗ₖ (H • (1 : Matrix M M ℂ)) :=
          kron_le_right htsum (smul_nonneg hH.le Matrix.PosSemidef.one.nonneg)
        _ = _ := by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    rw [← Finset.smul_sum]
    simpa only [smul_smul, inv_mul_cancel_left₀ hH.ne'] using
      smul_le_smul_of_nonneg_left both (inv_nonneg.mpr hH.le)

end Packing

end Nonadditivity.ShiftTests
