import CapacityGap.BinaryDPI
import CapacityGap.MaskIncrement
import QIT.Classical.CQState
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Information in one parity answer from its actual effect on the memory. -/
noncomputable section
namespace Nonadditivity.NodeEntropy
open Entropy Channels Affinity
open scoped Matrix MatrixOrder ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

omit [Fintype d] [DecidableEq d] [AddCommGroup Y] in
private theorem entry (M : Y → Mat d) (u v : Y) (i j : d) :
    QIT.Classical.blockDiagonal M (u,i) (v,j) = if u=v then M u i j else 0 := by
  change QIT.Classical.block (QIT.Classical.blockDiagonal M) u v i j = _
  by_cases h : u = v
  · subst v; simp
  · simp [h]

private def cq (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) (s : Y → DensityMatrix d) :
    DensityMatrix (Y × d) where
  matrix := QIT.Classical.blockDiagonal (fun y => (w y : ℂ) • (s y).matrix)
  positive := QIT.Classical.blockDiagonal_posSemidef _ (fun y => (s y).positive.smul (by exact_mod_cast hw y))
  normalized := by
    rw [QIT.Classical.blockDiagonal_trace]
    simp only [Matrix.trace_smul, DensityMatrix.normalized, smul_eq_mul, mul_one]
    exact_mod_cast hs

omit [AddCommGroup Y] in
private theorem cq_entropy (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) (s : Y → DensityMatrix d) :
    (cq w hw hs s).vonNeumann = shannon w + ∑ y, w y * (s y).vonNeumann := by
  apply FlagEntropy.entropy_of_flags w hw hs s _
  · intro f i j
    simp [cq, entry, Matrix.smul_apply]
  · intro f g h i j
    simp [cq, entry, h]

private def rotate (k : Y) : Equiv.Perm (Y × d) := Equiv.prodCongr (Equiv.addRight k) (Equiv.refl d)

private def shift (k : Y) : unitary (Mat (Y×d)) :=
  ⟨(rotate k).permMatrix ℂ, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

private theorem shift_apply (k : Y) (X : Mat (Y×d)) (u v : Y) (i j : d) :
    Collision.translate shift k X (u,i) (v,j) = X (u+k,i) (v+k,j) := by
  simp only [Collision.translate, shift, Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply,
    Equiv.Perm.inv_def, Equiv.symm_symm, id_eq]
  rfl

omit [DecidableEq Y] in
private theorem uniform_sum : (∑ _ : Y, (Fintype.card Y : ℝ)⁻¹) = 1 := by
  simp [Fintype.card_ne_zero]

private theorem uniform_twirl (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1) (s : Y → DensityMatrix d) :
    let β := DensityMatrix.mixture w hw hs s
    let a := cq w hw hs s
    let b := cq (fun _ : Y => (Fintype.card Y : ℝ)⁻¹) (fun _ => by positivity) uniform_sum (fun _ => β)
    (KrausChannel.uniformUnitary (shift (d:=d) (Y:=Y))).map a.matrix = b.matrix ∧
      ∀ k, Collision.translate (shift (d:=d)) k b.matrix = b.matrix := by
  dsimp only
  let N : ℝ := Fintype.card Y
  let a := cq w hw hs s
  let β := DensityMatrix.mixture w hw hs s
  have hβ (i j : d) : β.matrix i j = ∑ y, (w y : ℂ)*(s y).matrix i j := by
    simp [β, DensityMatrix.mixture, Matrix.sum_apply, Matrix.smul_apply]
  constructor
  · ext ⟨u,i⟩ ⟨v,j⟩ : 1
    simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    change (∑ k, ((1/N:ℝ):ℂ) * Collision.translate (shift (d:=d)) k a.matrix (u,i) (v,j)) = _
    simp only [shift_apply, a, cq, entry, add_right_cancel_iff, Matrix.smul_apply, smul_eq_mul]
    by_cases h : u=v
    · simp only [h, if_true, ← Finset.mul_sum, one_div]
      change ((N⁻¹:ℝ):ℂ) * (∑ y, (w (v+y) : ℂ)*(s (v+y)).matrix i j) = ((N⁻¹:ℝ):ℂ) * β.matrix i j
      congr 1
      exact (Equiv.sum_comp (Equiv.addLeft v) (fun y => (w y : ℂ)*(s y).matrix i j)).trans (hβ i j).symm
    · simp [h]
  · intro k
    ext ⟨u,i⟩ ⟨v,j⟩ : 1
    simp [shift_apply, cq, entry]

omit [AddCommGroup Y] in
private theorem block_test (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1)
    (s : Y → DensityMatrix d) (E : Y → Mat d) :
    ((cq w hw hs s).matrix * QIT.Classical.blockDiagonal E).trace.re =
      ∑ y, w y * ((s y).matrix * E y).trace.re := by
  change (QIT.Classical.blockDiagonal _ * QIT.Classical.blockDiagonal E).trace.re = _
  rw [QIT.Classical.blockDiagonal_mul, QIT.Classical.blockDiagonal_trace, Complex.re_sum]
  simp [Matrix.trace_smul]

omit [AddCommGroup Y] in
private theorem controlled_effect (E : Y → Mat d) (h₀ : ∀ y, 0 ≤ E y) (h₁ : ∀ y, E y ≤ 1) :
    0 ≤ QIT.Classical.blockDiagonal E ∧ QIT.Classical.blockDiagonal E ≤ 1 := by
  refine ⟨(QIT.Classical.blockDiagonal_posSemidef _ (fun y => Matrix.nonneg_iff_posSemidef.mp (h₀ y))).nonneg, ?_⟩
  have h := QIT.Classical.blockDiagonal_posSemidef (fun y => 1-E y) (fun y => Matrix.le_iff.mp (h₁ y))
  rw [QIT.Classical.blockDiagonal_sub] at h
  have hone : QIT.Classical.blockDiagonal (fun _ : Y => (1 : Mat d)) = 1 := by
    ext ⟨u,i⟩ ⟨v,j⟩ : 1
    by_cases h : u=v <;> simp [entry, Matrix.one_apply, h]
  rw [hone] at h
  exact h

/-- One parity node of the recovery tree. Different label-conditioned effects
are allowed, and their sum is bounded on every memory state. -/
theorem one_node (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1)
    (s : Y → DensityMatrix d) (E : Y → Mat d) (h₀ : ∀ y, 0 ≤ E y) (h₁ : ∀ y, E y ≤ 1)
    (cap : ℝ) (hc : 1 ≤ cap) (hpack : ∑ y, E y ≤ cap • (1 : Mat d)) :
    let β := DensityMatrix.mixture w hw hs s
    let χ := β.vonNeumann - ∑ y, w y * (s y).vonNeumann
    let err := ∑ y, w y * (1 - ((s y).matrix*E y).trace.re)
    shannon w - χ ≤ Real.log cap + err * Real.log (Fintype.card Y) + Real.log 2 := by
  let β := DensityMatrix.mixture w hw hs s
  let N : ℝ := Fintype.card Y
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let a := cq w hw hs s
  let b := cq (fun _ : Y => N⁻¹) (fun _ => inv_nonneg.mpr hN.le) uniform_sum (fun _ => β)
  let P := QIT.Classical.blockDiagonal E
  obtain ⟨havg,hfix⟩ := uniform_twirl w hw hs s
  have hid : (shift (0 : Y) : unitary (Mat (Y×d))) = 1 := by
    apply Subtype.ext
    have hz : (rotate (d:=d) (0:Y)) = 1 := by ext x <;> simp [rotate]
    simp [shift, hz]
  have hd : a.matrix ≤ N • b.matrix := by
    apply le_card_smul_twirl a b shift 0 hid
    rw [← havg]
    simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ext i j : 1
    simp [a, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hD : relativeEntropy a b = b.vonNeumann - a.vonNeumann :=
    MaskIncrement.entropy_of_erase _ _ _ havg hfix
  have hp := controlled_effect E h₀ h₁
  have hq : (b.matrix*P).trace.re ≤ cap/N := by
    rw [show (b.matrix*P).trace.re = _ from block_test _ _ _ _ E, ← Finset.mul_sum,
      ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    have hm := trace_mono _ β.positive hpack
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, β.normalized] at hm
    simpa [inv_mul_eq_div, Complex.real_smul] using
      mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hN.le)
  have h := BinaryDPI.binary_test a b hd P hp.1 hp.2 hq
  have habs : (a.matrix*P).trace.re ≤ 1 := by
    simpa only [Matrix.mul_one, a.normalized, Complex.one_re] using trace_mono _ a.positive hp.2
  have hba := cq_entropy (fun _ : Y => N⁻¹) (fun _ => inv_nonneg.mpr hN.le) uniform_sum (fun _ => β)
  have hu : shannon (fun _ : Y => N⁻¹) = Real.log N := by
    rw [shannon, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change -(N*(N⁻¹ * Real.log N⁻¹)) = Real.log N
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, Real.log_inv, neg_neg]
  have hS : b.vonNeumann = Real.log N + β.vonNeumann := by
    rw [hba, hu, ← Finset.sum_mul, uniform_sum, one_mul]
  have hA : a.vonNeumann = _ := cq_entropy w hw hs s
  have htrue := block_test w hw hs s E
  change (a.matrix*P).trace.re = _ at htrue
  rw [hD, hS, hA, Real.log_div (zero_lt_one.trans_le hc).ne' hN.ne'] at h
  have hlog := Real.log_nonneg hc
  have hacc := mul_le_mul_of_nonneg_right habs hlog
  dsimp only
  rw [show (∑ y, w y*(1-((s y).matrix*E y).trace.re)) = 1-(a.matrix*P).trace.re by
    simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hs, htrue]]
  change _ ≤ Real.log cap + _ * Real.log N + _
  nlinarith only [h, hacc]

/-- At a high-entropy parity node, the accepted-test list bound leaves at
least one third of the answer entropy in the quantum memory, up to the
specified bin width, posterior rejection, and binary entropy cost. -/
theorem high_node (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1)
    (s : Y → DensityMatrix d) (E : Y → Mat d) (h₀ : ∀ y, 0 ≤ E y) (h₁ : ∀ y, E y ≤ 1)
    (H ω : ℝ) (hH : 1 ≤ H) (hω : 0 ≤ ω) (high : Real.log H ≤ 2*shannon w/3)
    (hpack : ∑ y, E y ≤ (H*Real.exp ω) • (1 : Mat d)) :
    let β := DensityMatrix.mixture w hw hs s
    let err := ∑ y, w y * (1-((s y).matrix*E y).trace.re)
    shannon w / 3 - ω - err * Real.log (Fintype.card Y) - Real.log 2 ≤
      β.vonNeumann-∑ y, w y*(s y).vonNeumann := by
  have hc : 1 ≤ H * Real.exp ω := one_le_mul_of_one_le_of_one_le hH (Real.one_le_exp hω)
  have h := one_node w hw hs s E h₀ h₁ _ hc hpack
  dsimp only at h ⊢
  rw [Real.log_mul (zero_lt_one.trans_le hH).ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith only [h, high]

end Nonadditivity.NodeEntropy
