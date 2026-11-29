import CapacityGap.Tilt
import CapacityGap.Moment
import Nonadditivity.Entropy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Conditional entropy of physical states from their surviving Weyl coefficients. -/
noncomputable section
namespace Nonadditivity.MaskedPurity

open Entropy
open scoped Matrix ComplexConjugate ComplexOrder

variable {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
  [Fintype V] [Nonempty V] [DecidableEq V]

/-- Parseval for a full trace-orthogonal unitary error basis. It suffices to
assume the Gram identity and the cardinality. -/
theorem parseval (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) :
    (Fintype.card d : ℝ) * ρ.purity = ∑ i, Complex.normSq (ρ.matrix * W i).trace := by
  classical
  let D : ℂ := Fintype.card d
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero
  have coordinate (c : V → ℂ) (i : V) :
      ((∑ j, c j • (W j)ᴴ) * W i).trace = D * c i := by
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul,
      horth, smul_eq_mul, mul_ite, D, mul_comm]
  have hli : LinearIndependent ℂ (fun i => (W i)ᴴ) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc i
    have h := coordinate c i
    rw [hc, Matrix.zero_mul, Matrix.trace_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd
  have hdim : Fintype.card V = Module.finrank ℂ (Matrix d d ℂ) := by
    simpa [Module.finrank_matrix, pow_two] using hcard
  let B := basisOfLinearIndependentOfCardEqFinrank hli hdim
  have hB : ⇑B = fun i => (W i)ᴴ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let c := fun i => B.repr ρ.matrix i
  have hsum : ∑ i, c i • (W i)ᴴ = ρ.matrix := by simpa [hB, c] using B.sum_repr ρ.matrix
  have hc (i : V) : D * c i = (ρ.matrix * W i).trace := by rw [← coordinate, hsum]
  have adj (i : V) : (ρ.matrix * (W i)ᴴ).trace = conj (ρ.matrix * W i).trace := by
    change _ = star _
    rw [Matrix.trace_mul_comm, ← Matrix.trace_conjTranspose]
    simp [Matrix.conjTranspose_mul, ρ.positive.isHermitian.eq]
  have hs : (ρ.matrix * ρ.matrix).trace = ∑ i, c i * (ρ.matrix * (W i)ᴴ).trace := by
    conv_lhs => arg 1; rhs; rw [← hsum]
    simp [Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  have heq : D * (ρ.purity : ℂ) = ∑ i, (Complex.normSq (ρ.matrix * W i).trace : ℂ) := by
    rw [← ρ.trace_square_eq_purity, hs, Finset.mul_sum]
    simp [← mul_assoc, hc, adj, Complex.mul_conj]
  dsimp [D] at heq
  exact_mod_cast heq

/-- A family of actual conditional density matrices with the Weyl mask
action has its mean entropy deficit bounded by the radial moment. -/
theorem entropyFromMaskedCoefficients {m : ℕ} (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) (σ : (Fin m → Bool) → DensityMatrix d)
    (support : V → Finset (Fin m))
    (hmask : ∀ b i, ((σ b).matrix * W i).trace =
      if ∀ j ∈ support i, b j = true then (ρ.matrix * W i).trace else 0)
    {v w R : ℝ} (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hmoment : (∑ i, w ^ (support i).card * Complex.normSq (ρ.matrix * W i).trace) ≤ Real.exp R) :
    (∑ b, Tilt.maskMass v b * (Real.log (Fintype.card d) - (σ b).vonNeumann)) ≤
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + R := by
  let a := fun i => Complex.normSq (ρ.matrix * W i).trace
  have hpurity (b : Fin m → Bool) :
      (∑ i, (if ∀ j ∈ support i, b j = true then (1:ℝ) else 0) * a i) =
      (Fintype.card d : ℝ) * (σ b).purity := by
    rw [parseval W hcard horth]
    apply Finset.sum_congr rfl
    intro i _
    rw [hmask]
    split_ifs <;> simp [a]
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  apply Tilt.entropyDeficitFromMoment support a _ hv hv' hw hw' _ _ hmoment
  · intro b
    rw [hpurity]
    exact mul_pos hd (σ b).purity_pos
  · intro b
    rw [hpurity, Real.log_mul hd.ne' (σ b).purity_pos.ne']
    linarith only [(σ b).vonNeumann_ge_neg_log_purity]


open scoped Kronecker Matrix.Norms.L2Operator

/-- Flatten the supports of all block labels into the one mask on the entire input. -/
def productSupport {m n : ℕ} (s : V → Finset (Fin m)) (x : Fin n → V) : Finset (Fin (n*m)) :=
  (Finset.univ.sigma (fun i => s (x i))).map
    (((Equiv.sigmaEquivProd (Fin n) (Fin m)).trans finProdFinEquiv).toEmbedding)

omit [Nonempty d] [DecidableEq d] in
private theorem gram_product {n : ℕ} (A B : Fin n → Matrix d d ℂ) :
    ((Moment.blockTensor A)ᴴ * Moment.blockTensor B).trace = ∏ i, ((A i)ᴴ * B i).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Moment.blockTensor, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_sum]

/-- One fixed one-block spectral bound controls the entropy deficit at every
blocklength and for an arbitrary, possibly entangled input. The coefficient
action in the hypothesis specifies the physical conditional mask outputs. -/
theorem entropyAllBlocks {m : ℕ} (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (s : V → Finset (Fin m)) {v w L : ℝ}
    (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hHerm : (∑ i, ((w ^ (s i).card : ℝ) : ℂ) • (W i ⊗ₖ (W i)ᴴ)).IsHermitian)
    (hSpec : ‖∑ i, ((w ^ (s i).card : ℝ) : ℂ) • (W i ⊗ₖ (W i)ᴴ)‖ ≤ Real.exp L)
    (n : ℕ) (ρ : DensityMatrix (Fin n → d))
    (σ : (Fin (n*m) → Bool) → DensityMatrix (Fin n → d))
    (hmask : ∀ b (x : Fin n → V), ((σ b).matrix * Moment.blockTensor (fun i => W (x i))).trace =
      if ∀ j ∈ productSupport s x, b j = true then
        (ρ.matrix * Moment.blockTensor (fun i => W (x i))).trace else 0) :
    (∑ b, Tilt.maskMass v b *
      (Real.log (Fintype.card (Fin n → d)) - (σ b).vonNeumann)) ≤
      ((n*m:ℕ):ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + n * L := by
  classical
  let U (x : Fin n → V) := Moment.blockTensor (fun i => W (x i))
  have hc : Fintype.card (Fin n → V) = Fintype.card (Fin n → d) ^ 2 := by
    simp [hcard, ← pow_mul, Nat.mul_comm 2 n]
  have ho (x y : Fin n → V) : ((U x)ᴴ * U y).trace =
      if x = y then (Fintype.card (Fin n → d) : ℂ) else 0 := by
    rw [show ((U x)ᴴ * U y).trace = _ from gram_product _ _, show
      (∏ i, ((W (x i))ᴴ * W (y i)).trace) =
        ∏ i, (if x i = y i then (Fintype.card d : ℂ) else 0) from
          Finset.prod_congr rfl (fun i _ => horth _ _)]
    simp [Fintype.prod_ite_zero, funext_iff]
  apply entropyFromMaskedCoefficients U hc ho ρ σ (productSupport s) hmask hv hv' hw hw'
  have hm := Moment.product_moment_le (fun i => w ^ (s i).card) W hHerm
    ρ.matrix ρ.positive ρ.normalized
  have hp (x : Fin n → V) : w ^ (productSupport s x).card = ∏ i, w ^ (s (x i)).card := by
    simp [productSupport, Finset.card_sigma, Finset.prod_pow_eq_pow_sum]
  simp_rw [hp]
  refine hm.trans ?_
  rw [Fintype.card_fin, Real.exp_nat_mul]
  gcongr

end Nonadditivity.MaskedPurity
