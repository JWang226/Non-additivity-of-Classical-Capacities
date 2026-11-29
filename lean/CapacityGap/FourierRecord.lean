import CapacityGap.Affinity
import CapacityGap.RecordEntropy
import CapacityGap.FlagEntropy
import CapacityGap.ShiftTests
import Nonadditivity.PureChannelEntropy

/-! Operator normalization and bipartite marginals for the vectorized
coefficients of the square root of a physical state. -/
noncomputable section
namespace Nonadditivity.FourierRecord
open Entropy Channels QIT
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate NNReal
variable {D W M : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Nonempty M]

def mass {I : Type*} [Fintype I] (v : I → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

theorem mass_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [DecidableEq D] [Nonempty D] in
private theorem zero_vec (v : D → ℂ) (h : mass v = 0) : v = 0 := by
  funext i
  apply Complex.normSq_eq_zero.mp
  apply le_antisymm _ (Complex.normSq_nonneg _)
  exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg (v j))
    (Finset.mem_univ i)).trans_eq h

/-- Use a fixed coordinate pure state at zero mass, which makes the
normalized ket total without perturbing any weighted state. -/
def unitVec (v : D → ℂ) : D → ℂ :=
  if mass v = 0 then Pi.single (Classical.choice ‹Nonempty D›) 1
  else fun i => (((Real.sqrt (mass v))⁻¹ : ℝ):ℂ) * v i

theorem unit_norm (v : D → ℂ) : mass (unitVec v) = 1 := by
  by_cases h : mass v = 0
  · rw [unitVec, if_pos h]
    simp [mass, Pi.single_apply, apply_ite]
  · have hp := lt_of_le_of_ne (mass_nonneg v) (Ne.symm h)
    have hr : (Real.sqrt (mass v))⁻¹ * (Real.sqrt (mass v))⁻¹ * mass v = 1 := by
      field_simp [(Real.sqrt_pos.2 hp).ne']
      nlinarith only [Real.sq_sqrt hp.le]
    rw [unitVec, if_neg h]
    simpa only [mass, Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum] using hr

def ket (v : D → ℂ) : DensityMatrix D := pureState (unitVec v) (unit_norm v)

theorem ket_pure (v : D → ℂ) : (ket v).vonNeumann = 0 := pureState_entropy_zero _ _

/-- The Born weight times the normalized ket is exactly its raw rank-one
matrix, including when the coefficient vanishes. -/
theorem weighted_ket (v : D → ℂ) :
    (mass v : ℂ) • (ket v).matrix = QIT.rankOneMatrix v := by
  by_cases h : mass v = 0
  · rw [h, Complex.ofReal_zero, zero_smul, zero_vec v h]
    ext i j : 1
    simp
  have hp := lt_of_le_of_ne (mass_nonneg v) (Ne.symm h)
  have hc : mass v * ((Real.sqrt (mass v))⁻¹*(Real.sqrt (mass v))⁻¹) = 1 := by
    field_simp [(Real.sqrt_pos.2 hp).ne']
    nlinarith only [Real.sq_sqrt hp.le]
  have hc' := congrArg Complex.ofReal hc
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at hc'
  ext i j : 1
  simp only [ket, pureState, unitVec, if_neg h, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
    QIT.rankOneMatrix_apply]
  linear_combination (v i * conj (v j)) * hc'

/-- The physical word ensemble with Born weights and normalized actual kets. -/
def vectorEnsemble (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) : QIT.Ensemble W D where
  probs w := ⟨mass (v w), mass_nonneg _⟩
  weights_sum := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    exact hv
  states w := FlagEntropy.toState (ket (v w))

omit [DecidableEq W] in
theorem vector_average (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) :
    (vectorEnsemble v hv).averageState.matrix = ∑ w, QIT.rankOneMatrix (v w) := by
  rw [QIT.Ensemble.averageState_matrix]
  apply Finset.sum_congr rfl
  intro w _
  change (⟨mass (v w), mass_nonneg _⟩ : ℝ≥0) • (ket (v w)).matrix = _
  exact weighted_ket _

private theorem trB_sum {R A I : Type*} [Fintype R] [Fintype I] (S : I → CMatrix (A × R)) :
    QIT.partialTraceB (∑ i, S i) = ∑ i, QIT.partialTraceB (S i) := by
  ext j k : 1
  simp only [QIT.partialTraceB, Matrix.sum_apply]
  rw [Finset.sum_comm]
private theorem trA_sum {R A I : Type*} [Fintype A] [Fintype I] (S : I → CMatrix (A × R)) :
    QIT.partialTraceA (∑ i, S i) = ∑ i, QIT.partialTraceA (S i) := by
  ext j k : 1
  simp only [QIT.partialTraceA, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq M] [Nonempty M] in
theorem partial_left (C : Matrix M M ℂ) :
    QIT.partialTraceB (QIT.rankOneMatrix (Flagged.bellAmplitude C)) = C*Cᴴ := by
  ext i j : 1
  rfl

omit [DecidableEq M] [Nonempty M] in
theorem partial_right (C : Matrix M M ℂ) :
    QIT.partialTraceA (QIT.rankOneMatrix (Flagged.bellAmplitude C)) = (Cᴴ*C)ᵀ := by
  ext i j : 1
  change (∑ k, C k i * star (C k j)) = ∑ k, star (C k j) * C k i
  simp only [mul_comm]

omit [DecidableEq M] [Nonempty M] in
theorem mass_trace (C : Matrix M M ℂ) : mass (Flagged.bellAmplitude C) = (Cᴴ * C).trace.re := by
  rw [← Flagged.bell_overlap, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm, Complex.mul_conj]

omit [DecidableEq W] [Nonempty M] in
theorem mass_sum (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (h : ∑ w, (C w)ᴴ*C w = β.matrix) :
    ∑ w, mass (Flagged.bellAmplitude (C w)) = 1 := by
  simp_rw [mass_trace]
  rw [← Complex.re_sum, ← Matrix.trace_sum, h, β.normalized, Complex.one_re]

omit [DecidableEq W] in
/-- The two average marginals of the classical Fourier word's two-copy
quantum memory are the density β and its entrywise conjugate. -/
theorem coefficient_marginals (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (hl : ∑ w, C w * (C w)ᴴ = β.matrix) (hr : ∑ w, (C w)ᴴ*C w = β.matrix) :
    let E := vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)
    E.averageState.marginalA = FlagEntropy.toState β ∧ E.averageState.marginalB = FlagEntropy.toState β.conjugate := by
  constructor
  · apply QIT.State.ext
    rw [QIT.State.marginalA_matrix, vector_average, trB_sum]
    simpa only [partial_left] using hl
  · apply QIT.State.ext
    rw [QIT.State.marginalB_matrix, vector_average, trA_sum]
    simpa only [partial_right, ← Matrix.transpose_sum] using congrArg Matrix.transpose hr

omit [DecidableEq W] in
/-- Actual Holevo information in nats of the normalized coefficient register
is bounded by twice the von Neumann entropy of the memory marginal. -/
theorem coefficient_information (C : W → Matrix M M ℂ) (β : DensityMatrix M)
    (hl : ∑ w, C w*(C w)ᴴ = β.matrix) (hr : ∑ w, (C w)ᴴ*C w = β.matrix) :
    (vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)).holevoInformation *
      Real.log 2 ≤ 2*β.vonNeumann := by
  let E := vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) (mass_sum C β hr)
  obtain ⟨hA,hB⟩ := coefficient_marginals C β hl hr
  have eq : (FlagEntropy.toState β.conjugate).vonNeumann = (FlagEntropy.toState β).vonNeumann := by
    apply mul_right_cancel₀ (Real.log_pos one_lt_two).ne'
    rw [FlagEntropy.toState_entropy, FlagEntropy.toState_entropy, DensityMatrix.conjugate_entropy]
  have hm := RecordEntropy.memory_upper E (FlagEntropy.toState β).vonNeumann
    (congrArg QIT.State.vonNeumann hA) ((congrArg QIT.State.vonNeumann hB).trans eq)
  simpa only [mul_assoc, FlagEntropy.toState_entropy] using mul_le_mul_of_nonneg_right hm (Real.log_pos one_lt_two).le

open scoped Kronecker

omit [Nonempty M] in
/-- Orthogonality of the residual labels and the square-root expansion
give both physical marginal identities with ordinary memory trace. -/
theorem marginals_from_expansion {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → Matrix M M ℂ) (D : W → Matrix R R ℂ) (b : DensityMatrix (M × R))
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) =
      ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b) :
    (∑ w, C w*(C w)ᴴ) = QIT.partialTraceB b.matrix ∧
      (∑ w, (C w)ᴴ*C w) = QIT.partialTraceB b.matrix := by
  let S := ∑ w, C w ⊗ₖ D w
  let N : ℂ := Fintype.card R
  have hn : N ≠ 0 := by dsimp [N]; exact_mod_cast Fintype.card_ne_zero (α:=R)
  have rt : (Affinity.root b)ᴴ = Affinity.root b := (Affinity.root_psd b).isHermitian.eq
  have hr : ((Real.sqrt (Fintype.card R) : ℝ):ℂ)*((Real.sqrt (Fintype.card R) : ℝ):ℂ) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rfl
  have h₁ : S*Sᴴ = N • b.matrix := by
    dsimp [S]; rw [hexp, Matrix.conjTranspose_smul, rt, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Affinity.root_sq, Complex.star_def, Complex.conj_ofReal, hr]
  have h₂ : Sᴴ*S = N • b.matrix := by
    dsimp [S]; rw [hexp, Matrix.conjTranspose_smul, rt, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Affinity.root_sq, Complex.star_def, Complex.conj_ofReal, hr]
  have right (v w : W) : (D v*(D w)ᴴ).trace = if w=v then N else 0 := by
    rw [Matrix.trace_mul_comm, hD]
  have hk (X : CMatrix M) (Y : CMatrix R) :
      QIT.partialTraceB (Matrix.kroneckerMap (fun x y : ℂ => x*y) X Y) = Y.trace • X :=
    QIT.partialTraceB_kronecker X Y
  constructor
  · have hh := congrArg QIT.partialTraceB h₁
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
      Matrix.mul_sum, ← Matrix.mul_kronecker_mul, trB_sum, hk,
      right, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      QIT.partialTraceB_smul, ← Finset.smul_sum] at hh
    exact (smul_right_injective _ hn) hh
  · have hh := congrArg QIT.partialTraceB h₂
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, Matrix.sum_mul,
      Matrix.mul_sum, ← Matrix.mul_kronecker_mul, trB_sum, hk,
      hD, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      QIT.partialTraceB_smul, ← Finset.smul_sum] at hh
    exact (smul_right_injective _ hn) hh

omit [DecidableEq D] [Nonempty D] in
private theorem rankOne_trace (v : D → ℂ) (E : CMatrix D) :
    (QIT.rankOneMatrix v * E).trace = ∑ i, star (v i) * (E *ᵥ v) i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QIT.rankOneMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq W] in
/-- The word-weighted measurement of the normalized memory states equals
the quadratic form of the raw coefficient amplitudes. This turns the
shift-readout trace identity into an actual Born acceptance probability. -/
theorem born_average (v : W → D → ℂ) (E : W → CMatrix D) :
    (∑ w, mass (v w) * ((ket (v w)).matrix * E w).trace.re) =
      (∑ w, ∑ i, star (v w i) * (E w *ᵥ v w) i).re := by
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hh := congrArg (fun A : CMatrix D => (A * E w).trace.re) (weighted_ket (v w))
  simpa only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, rankOne_trace] using hh

variable {I : Type*} [Fintype I] [Nonempty I]

private def uniform (I : Type*) [Fintype I] : ℝ≥0 := (Fintype.card I : ℝ≥0)⁻¹

private theorem uniform_normalized : ∑ _ : I, uniform I = 1 := by simp [uniform, Fintype.card_ne_zero]

private def ensembleUniform (s : I → QIT.State D) : QIT.Ensemble I D :=
  ⟨fun _ => uniform I, uniform_normalized, s⟩

omit [DecidableEq D] [Nonempty D] in
private theorem trace_rank (v : D → ℂ) : (QIT.rankOneMatrix v).trace.re = mass v := by
  simp only [Matrix.trace, Matrix.diag_apply, QIT.rankOneMatrix_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_re, mass]

omit [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty I] in
/-- Orthogonality of phase characters kills the cross terms of the actual
purification projectors. No independence assumptions about labels are used. -/
theorem dephase (v : W → D → ℂ) (ψ : I → D → ℂ) (χ : I → W → ℂ)
    (hψ : ∀ y i, ψ y i = ∑ w, χ y w * v w i)
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0) :
    (∑ y, ((Fintype.card I : ℂ)⁻¹) • QIT.rankOneMatrix (ψ y)) = ∑ w, QIT.rankOneMatrix (v w) := by
  let c : ℂ := (Fintype.card I : ℂ)⁻¹
  ext i j : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, QIT.rankOneMatrix_apply, hψ,
    star_sum, star_mul]
  have term (y : I) : c*((∑ w, χ y w*v w i)*(∑ w, star (v w j)*star (χ y w))) =
      ∑ k, ∑ l, (v k i*star (v l j))*(c*χ y k*star (χ y l)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  change (∑ y, c*((∑ w, χ y w*v w i)*(∑ w, star (v w j)*star (χ y w)))) = _
  simp_rw [term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, c, hc, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem dephased_average (v : W → D → ℂ) (ψ : I → D → ℂ) (χ : I → W → ℂ)
    (hv : ∑ w, mass (v w) = 1) (hunit : ∀ y, mass (ψ y) = 1)
    (hψ : ∀ y i, ψ y i = ∑ w, χ y w * v w i)
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0) :
    (ensembleUniform (fun y => FlagEntropy.toState (ket (ψ y)))).averageState =
      (vectorEnsemble v hv).averageState := by
  apply QIT.State.ext
  rw [QIT.Ensemble.averageState_matrix, vector_average, ← dephase v ψ χ hψ hc]
  apply Finset.sum_congr rfl
  intro y _
  have ht := weighted_ket (ψ y)
  rw [hunit, Complex.ofReal_one, one_smul] at ht
  change (uniform I) • (ket (ψ y)).matrix = _
  rw [ht]
  ext i j : 1
  simp [uniform, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul]

private theorem vector_entropy (v : D → ℂ) : (FlagEntropy.toState (ket v)).vonNeumann = 0 := by
  have h := FlagEntropy.toState_entropy (ket v)
  rw [ket_pure] at h
  exact (mul_eq_zero.mp h).resolve_right (Real.log_pos one_lt_two).ne'

omit [DecidableEq W] in
private theorem prob_entropy (v : W → D → ℂ) (hv : ∑ w, mass (v w)=1) :
    (-(∑ w, QIT.xlog2 ((vectorEnsemble v hv).probs w)))*Real.log 2 = shannon (fun w => mass (v w)) :=
  FlagEntropy.shannon_bits_to_nats (fun w => mass (v w))

omit [DecidableEq D] [Nonempty D] in
/-- The second subsystem of the vectorized transpose is the original
physical output, allowing the first subsystem to be traced out. -/
private theorem partial_purification (A : CMatrix D) :
    QIT.partialTraceA (QIT.rankOneMatrix (Flagged.bellAmplitude Aᵀ)) = A*Aᴴ := by
  ext i j : 1
  rfl

theorem word_gain (F : W → CMatrix D) (a : DensityMatrix D) (U : I → unitary (CMatrix D))
    (χ : I → W → ℂ)
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0)
    (hF : ∀ y, (U y : CMatrix D)*Affinity.root a*(U y : CMatrix D)ᴴ = ∑ w, χ y w • F w)
    (hv : ∑ w, mass (Flagged.bellAmplitude (F w)ᵀ)=1) :
    ((KrausChannel.uniformUnitary U).output a).vonNeumann - a.vonNeumann ≤
      shannon (fun w => mass (Flagged.bellAmplitude (F w)ᵀ)) := by
  classical
  let v (w : W) := Flagged.bellAmplitude (F w)ᵀ
  let T (y : I) := (U y : CMatrix D)*Affinity.root a*(U y : CMatrix D)ᴴ
  let ψ (y : I) := Flagged.bellAmplitude (T y)ᵀ
  let s (y : I) := a.unitaryConjugate (U y)
  have hm (y : I) : T y*(T y)ᴴ = (s y).matrix := by
    have hu : (U y : CMatrix D)ᴴ*(U y : CMatrix D) = 1 := Unitary.coe_star_mul_self _
    let X := Affinity.root a
    have hx : Xᴴ = X := (Affinity.root_psd a).isHermitian.eq
    change ((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)*((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)ᴴ =
      (U y : CMatrix D)*a.matrix*(U y : CMatrix D)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hx]
    rw [show ((U y : CMatrix D)*X*(U y : CMatrix D)ᴴ)*((U y : CMatrix D)*(X*(U y : CMatrix D)ᴴ)) =
      (U y : CMatrix D)*X*((U y : CMatrix D)ᴴ*(U y : CMatrix D))*X*(U y : CMatrix D)ᴴ by noncomm_ring,
      hu, Matrix.mul_one, Matrix.mul_assoc _ X X, show X*X=a.matrix from Affinity.root_sq a]
  have hmarg (y : I) : QIT.partialTraceA (QIT.rankOneMatrix (ψ y)) = (s y).matrix :=
    (partial_purification (T y)).trans (hm y)
  have hψ (y : I) : mass (ψ y)=1 := by
    rw [← trace_rank, ← QIT.partialTraceA_trace (QIT.rankOneMatrix (ψ y)), hmarg, (s y).normalized, Complex.one_re]
  have he (y : I) (i : D×D) : ψ y i = ∑ w, χ y w*v w i := by
    change T y i.2 i.1 = _
    rw [show T y = _ from hF y, Matrix.sum_apply]
    rfl
  let orbit := ensembleUniform (fun y => FlagEntropy.toState (ket (ψ y)))
  let coeff := vectorEnsemble v hv
  have hs (y : I) : orbit.marginalBipartiteB.states y = FlagEntropy.toState (s y) := by
    apply QIT.State.ext
    change QIT.partialTraceA (ket (ψ y)).matrix = _
    have hh := weighted_ket (ψ y)
    rw [hψ, Complex.ofReal_one, one_smul] at hh
    rw [hh, hmarg]
    rfl
  let b := (KrausChannel.uniformUnitary U).output a
  have havg : orbit.marginalBipartiteB.averageState = FlagEntropy.toState b := by
    apply QIT.State.ext
    rw [QIT.Ensemble.averageState_matrix]
    change _ = (KrausChannel.uniformUnitary U).map a.matrix
    rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    apply Finset.sum_congr rfl
    intro y _
    rw [hs]
    change (uniform I) • (s y).matrix = _
    ext i j : 1
    simp [uniform, Matrix.smul_apply, NNReal.smul_def, Complex.real_smul, smul_eq_mul, s, DensityMatrix.unitaryConjugate, Matrix.star_eq_conjTranspose]
  have hEntropy (y : I) : (orbit.marginalBipartiteB.states y).vonNeumann * Real.log 2 = a.vonNeumann := by
    rw [hs, FlagEntropy.toState_entropy, DensityMatrix.unitaryConjugate_entropy]
  have hgain : orbit.marginalBipartiteB.holevoInformation * Real.log 2 = b.vonNeumann - a.vonNeumann := by
    rw [QIT.Ensemble.holevoInformation_def, sub_mul, havg, FlagEntropy.toState_entropy, Finset.sum_mul]
    simp only [mul_assoc, hEntropy]
    rw [← Finset.sum_mul, ← NNReal.coe_sum, orbit.marginalBipartiteB.weights_sum, NNReal.coe_one, one_mul]
  have hn := RecordEntropy.word_entropy orbit coeff (dephased_average v ψ χ hv hψ he hc)
    (fun w => vector_entropy _) _ rfl
  have ht := mul_le_mul_of_nonneg_right hn (Real.log_pos one_lt_two).le
  rw [hgain] at ht
  exact ht.trans_eq (prob_entropy v hv)

private theorem mass_transpose {A : Type*} [Fintype A] (X : CMatrix A) :
    mass (Flagged.bellAmplitude Xᵀ) = mass (Flagged.bellAmplitude X) := by
  simp only [mass, Flagged.bellAmplitude, Fintype.sum_prod_type, Matrix.transpose_apply]
  rw [Finset.sum_comm]

omit [Nonempty M] [DecidableEq M] in
/-- The physical residual Fourier modes have exactly their memory
coefficient weights, with the ordinary trace convention on both factors. -/
theorem mode_mass {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : CMatrix M) (D : CMatrix R) (hD : (Dᴴ*D).trace = Fintype.card R) :
    let c : ℂ := ((Real.sqrt (Fintype.card R))⁻¹ : ℝ)
    mass (Flagged.bellAmplitude ((c • (C ⊗ₖ D))ᵀ)) = mass (Flagged.bellAmplitude C) := by
  dsimp only
  let c : ℂ := ((Real.sqrt (Fintype.card R))⁻¹ : ℝ)
  let n : ℂ := Fintype.card R
  have hN : 0 < (Fintype.card R:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : c*c*n=1 := by
    have he : (Real.sqrt (Fintype.card R))⁻¹ * (Real.sqrt (Fintype.card R))⁻¹ * (Fintype.card R:ℝ)=1 := by
      field_simp [(Real.sqrt_pos.mpr hN).ne']
      nlinarith only [Real.sq_sqrt hN.le]
    dsimp only [c,n]
    exact_mod_cast he
  rw [mass_transpose, mass_trace, mass_trace, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, smul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_kronecker, hD]
  change (star c*c*((Cᴴ*C).trace*n)).re = _
  have hc : star c=c := Complex.conj_ofReal _
  rw [hc, show c*c*((Cᴴ*C).trace*n)=(c*c*n)*(Cᴴ*C).trace by ring, hnorm, one_mul]

/-- The Holevo gain under true physical residual conjugation is bounded by
the Shannon entropy of the classical word whose weights are the memory
coefficient masses. The purifying copy, second marginal and character
averages are constructed inside the proof. -/
theorem physical_word_gain {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → CMatrix M) (D : W → CMatrix R) (b : DensityMatrix (M × R))
    (U : I → unitary (CMatrix (M×R))) (χ : I → W → ℂ)
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b)
    (hmove : ∀ y w, (U y : CMatrix (M×R))*(C w ⊗ₖ D w)*(U y : CMatrix (M×R))ᴴ =
      χ y w • (C w ⊗ₖ D w))
    (hc : ∀ j k, ∑ y, ((Fintype.card I : ℂ)⁻¹ * χ y j * star (χ y k)) = if j=k then 1 else 0) :
    ((KrausChannel.uniformUnitary U).output b).vonNeumann - b.vonNeumann ≤
      shannon (fun w => mass (Flagged.bellAmplitude (C w))) := by
  let d₀ : ℂ := ((Real.sqrt (Fintype.card R):ℝ):ℂ)
  let F (w : W) : CMatrix (M×R) := d₀⁻¹ • (C w ⊗ₖ D w)
  have hn : d₀ ≠ 0 := by dsimp [d₀]; exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hF : Affinity.root b = ∑ w, F w := by
    dsimp [F]; rw [← Finset.smul_sum, hexp]
    change Affinity.root b = d₀⁻¹ • d₀ • Affinity.root b
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hm (y : I) : (U y : CMatrix (M×R))*Affinity.root b*(U y : CMatrix (M×R))ᴴ = ∑ w, χ y w • F w := by
    rw [hF, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    simp only [F, Matrix.mul_smul, Matrix.smul_mul, hmove, smul_comm (d₀⁻¹) (χ y w)]
  have hmass (w : W) : mass (Flagged.bellAmplitude (F w)ᵀ) = mass (Flagged.bellAmplitude (C w)) := by
    simpa only [F, d₀, Complex.ofReal_inv] using mode_mass (C w) (D w) (by simpa using hD w w)
  have hw : ∑ w, mass (Flagged.bellAmplitude (F w)ᵀ)=1 := by
    simp_rw [hmass, mass_trace]
    rw [← Complex.re_sum, ← Matrix.trace_sum, (marginals_from_expansion C D b hD hexp).2,
      QIT.partialTraceB_trace, b.normalized, Complex.one_re]
  simpa only [hmass] using word_gain F b U χ hc hm hw

/-- The actual memory marginal after tracing out residual coordinates. -/
def memory {R : Type*} [Fintype R] [DecidableEq R] (b : DensityMatrix (M×R)) : DensityMatrix M :=
  ⟨QIT.partialTraceB b.matrix, QIT.partialTraceB_posSemidef b.positive,
    (QIT.partialTraceB_trace b.matrix).trans b.normalized⟩

theorem memory_information_from_expansion {R : Type*} [Fintype R] [Nonempty R] [DecidableEq R]
    (C : W → CMatrix M) (D : W → CMatrix R) (b : DensityMatrix (M×R))
    (hD : ∀ v w, ((D v)ᴴ*D w).trace = if v=w then (Fintype.card R:ℂ) else 0)
    (hexp : (∑ w, C w ⊗ₖ D w) = ((Real.sqrt (Fintype.card R):ℝ):ℂ) • Affinity.root b) :
    ∃ hv : ∑ w, mass (Flagged.bellAmplitude (C w)) = 1,
      (vectorEnsemble (fun w => Flagged.bellAmplitude (C w)) hv).holevoInformation *
        Real.log 2 ≤ 2*(memory b).vonNeumann := by
  obtain ⟨hl,hr⟩ := marginals_from_expansion C D b hD hexp
  exact ⟨mass_sum C (memory b) hr, coefficient_information C (memory b) hl hr⟩

omit [Fintype W] in
/-- Convert the ordinary finite character orthogonality into the normalization
used by the genuine ensemble average. -/
theorem normalized_characters (χ : I → W → ℂ)
    (H : ∀ v w, ∑ y, χ y v*star (χ y w) = if v=w then (Fintype.card I:ℂ) else 0) (v w : W) :
    ∑ y, ((Fintype.card I : ℂ)⁻¹*χ y v*star (χ y w)) = if v=w then 1 else 0 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, H]
  split <;> simp [Fintype.card_ne_zero]

omit [DecidableEq W] in
/-- Multiplying the normalized shift-test Born probability by H recovers
the raw Fourier quadratic form. This identity applies to each query and
to each mask with its own operators. -/
theorem normalized_shift_test {X : Type*} [Fintype X] [AddCommGroup X]
    (C : W → CMatrix M) (E : X → CMatrix M) (s : W → X) (H : ℝ) (hH : 0 < H) :
    H*(∑ w, mass (Flagged.bellAmplitude (C w)) *
      ((ket (Flagged.bellAmplitude (C w))).matrix * (H⁻¹ • ShiftTests.shiftTest E (s w))).trace.re) =
      (∑ w, ∑ i, star (Flagged.bellAmplitude (C w) i) *
        (ShiftTests.shiftTest E (s w) *ᵥ Flagged.bellAmplitude (C w)) i).re := by
  rw [← born_average (fun w => Flagged.bellAmplitude (C w)) (fun w => ShiftTests.shiftTest E (s w)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp

end Nonadditivity.FourierRecord
