import CapacityGap.Affinity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Spectral window tests from the pair law of finite, possibly singular density matrices. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

private noncomputable def bit (τ : ℝ → Option L) (l : L) (x : ℝ) : ℝ :=
  if τ x = some l then 1 else 0

/-- The projector of a positive-eigenvalue window. A value tagged none lies
outside the bins, allowing the kernel to be omitted. -/
def window (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) : Mat d :=
  spectral (basis a) (fun i => bit τ l (a.weights i))

private theorem m_spectral (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i * g i) := by
  simp only [spectral, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

private theorem sum_spectral {I : Type*} [Fintype I] (U : unitary (Mat d)) (f : I → d → ℝ) :
    (∑ k, spectral U (f k)) = spectral U (fun i => ∑ k, f k i) := by
  unfold spectral
  rw [← map_sum]
  congr 1
  ext i j : 1
  by_cases h : i=j <;> simp [Matrix.sum_apply, h]

private theorem mono_spectral (U : unitary (Mat d)) {f g : d → ℝ} (h : ∀ i, f i ≤ g i) :
    spectral U f ≤ spectral U g := by
  have hn := (spectral_psd U (fun i => g i-f i) (fun i => sub_nonneg.mpr (h i))).nonneg
  apply sub_nonneg.mp
  convert hn using 1
  unfold spectral
  rw [← map_sub, Matrix.diagonal_sub]
  congr 2
  funext i
  simp

private theorem spec_one (U : unitary (Mat d)) : spectral U (fun _ => 1) = 1 := by
  simp [spectral]

omit [Fintype L] in
private theorem bit_nonneg (τ : ℝ → Option L) (l : L) (x : ℝ) : 0 ≤ bit τ l x := by
  unfold bit; split <;> norm_num

omit [Fintype L] in
theorem window_effect (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    0 ≤ window a τ l ∧ window a τ l ≤ 1 ∧ window a τ l * window a τ l = window a τ l := by
  refine ⟨(spectral_psd _ _ (fun i => bit_nonneg _ _ _)).nonneg, ?_, ?_⟩
  · rw [← spec_one (basis a)]
    apply mono_spectral
    intro i
    unfold bit; split <;> norm_num
  · unfold window
    rw [m_spectral]
    congr 1
    funext i
    unfold bit; split <;> norm_num

private theorem window_sum_le (a : DensityMatrix d) (τ : ℝ → Option L) : ∑ l, window a τ l ≤ 1 := by
  unfold window
  rw [sum_spectral, ← spec_one (basis a)]
  apply mono_spectral
  intro i
  cases h : τ (a.weights i) <;> simp [bit, h]

/-- The matched-bin test on the original Hilbert space. -/
def binnedEffect (a b : DensityMatrix d) (τ υ : ℝ → Option L) : Mat d :=
  ∑ l, window b υ l * window a τ l * window b υ l

theorem binned_effect_bounds (a b : DensityMatrix d) (τ υ : ℝ → Option L) :
    0 ≤ binnedEffect a b τ υ ∧ binnedEffect a b τ υ ≤ 1 := by
  have hQ (l : L) := window_effect b υ l
  have hP (l : L) := window_effect a τ l
  have hs (l : L) : (window b υ l)ᴴ = window b υ l :=
    (Matrix.nonneg_iff_posSemidef.mp (hQ l).1).isHermitian.eq
  constructor
  · apply Finset.sum_nonneg
    intro l _
    simpa only [hs] using ((Matrix.nonneg_iff_posSemidef.mp (hP l).1).mul_mul_conjTranspose_same
      (window b υ l)).nonneg
  · apply le_trans _ (window_sum_le b υ)
    apply Finset.sum_le_sum
    intro l _
    have h := (Matrix.le_iff.mp (hP l).2.1).mul_mul_conjTranspose_same (window b υ l)
    simpa only [hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (hQ l).2.2,
      ← Matrix.le_iff] using h

private def binMass (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) : Mat d :=
  spectral (basis a) (fun i => a.weights i * bit τ l (a.weights i))

omit [Fintype L] in
private theorem mass_props (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    0 ≤ binMass a τ l ∧ binMass a τ l ≤ a.matrix ∧
      binMass a τ l * window a τ l = binMass a τ l ∧
      window a τ l * binMass a τ l = binMass a τ l := by
  refine ⟨(spectral_psd _ _ (fun i => mul_nonneg (a.weights_nonneg i) (bit_nonneg _ _ _))).nonneg,
    ?_, ?_, ?_⟩
  · rw [← spectral_weights a]
    apply mono_spectral
    intro i
    unfold bit
    split <;> simp [a.weights_nonneg]
  all_goals
    unfold binMass window
    rw [m_spectral]
    congr 1
    funext i
    unfold bit; split <;> simp

private theorem mass_sum (a : DensityMatrix d) (τ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) : ∑ l, binMass a τ l = a.matrix := by
  unfold binMass
  rw [sum_spectral, ← spectral_weights a]
  congr 1
  funext i
  cases h : τ (a.weights i) with
  | none => simp [hc i h]
  | some l => simp [bit, h, mul_ite]

/-- Joint probability that the two measured eigenvalues occupy the same
positive bin, in the actual spectral-pair law. -/
def agreedMass (a b : DensityMatrix d) (τ υ : ℝ → Option L) : ℝ :=
  ∑ l, ∑ i, ∑ j, (a.weights i * bit τ l (a.weights i)) * bit υ l (b.weights j) *
      mix (basis a) (basis b) i j

/-- The probability appearing in the acceptance bound is exactly the
mismatched-bin mass for successive spectral measurements, including kernels. -/
theorem disagreement_eq (a b : DensityMatrix d) (τ υ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) :
    1-agreedMass a b τ υ =
      ∑ i, ∑ j, if τ (a.weights i) = υ (b.weights j) then 0
        else a.weights i * mix (basis a) (basis b) i j := by
  let w (i j : d) := a.weights i * mix (basis a) (basis b) i j
  have hnorm : (∑ i, ∑ j, w i j) = 1 := by
    simp only [w, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have rearr : agreedMass a b τ υ = ∑ i, ∑ j, ∑ l,
      (a.weights i * bit τ l (a.weights i)) * bit υ l (b.weights j) *
        mix (basis a) (basis b) i j := by
    rw [agreedMass, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [← hnorm, rearr, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases tx : τ (a.weights i) with
  | none =>
    have hzero := hc i tx
    simp [w, bit, hzero]
  | some l =>
    cases ty : υ (b.weights j) with
    | none => simp [w, bit, tx, ty]
    | some v =>
      by_cases h : l=v <;> simp [w, bit, tx, ty, h, mul_ite, ite_mul]

private theorem accepted_bin (A B P Q : Mat d) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hP : 0 ≤ P) (hQ : Qᴴ = Q) (hBP : B*P=B) (hPB : P*B=B) :
    2*(B*Q).trace.re - B.trace.re ≤ (A*(Q*P*Q)).trace.re := by
  let J := 1-Q
  have hJ : Jᴴ = J := by simp [J, hQ]
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp hP).mul_mul_conjTranspose_same J
  rw [hJ] at h₁
  have hpos := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg
    (Matrix.nonneg_iff_posSemidef.mp hB) h₁)).1
  have hcyc : (B*Q*P).trace = (B*Q).trace := by rw [Matrix.trace_mul_cycle, hPB]
  have heq : B*(J*P*J) = B*P - B*P*Q - B*Q*P + B*(Q*P*Q) := by
    dsimp [J]; noncomm_ring
  rw [heq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hcyc, hBP] at hpos
  change 0 ≤ (B.trace.re - (B*Q).trace.re - (B*Q).trace.re + (B*(Q*P*Q)).trace.re) at hpos
  have h₂ := (Matrix.nonneg_iff_posSemidef.mp hP).mul_mul_conjTranspose_same Q
  rw [hQ] at h₂
  have hm := trace_mono _ h₂ hBA
  rw [Matrix.trace_mul_comm (Q*P*Q) B, Matrix.trace_mul_comm (Q*P*Q) A] at hm
  linarith only [hpos, hm]

/-- Noncommuting eigenwindows preserve acceptance to within twice the
spectral-pair disagreement probability. Null eigenvalues need no bin. -/
theorem binned_acceptance (a b : DensityMatrix d) (τ υ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) :
    1-2*(1-agreedMass a b τ υ) ≤ (a.matrix * binnedEffect a b τ υ).trace.re := by
  let B := binMass a τ
  let P := window a τ
  let Q := window b υ
  have h (l : L) := accepted_bin a.matrix (B l) (P l) (Q l) (mass_props a τ l).1
    (mass_props a τ l).2.1 (window_effect a τ l).1
    (Matrix.nonneg_iff_posSemidef.mp (window_effect b υ l).1).isHermitian.eq
    (mass_props a τ l).2.2.1 (mass_props a τ l).2.2.2
  have hh := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => h l)
  have hag : (∑ l, (B l*Q l).trace.re) = agreedMass a b τ υ := by
    unfold agreedMass
    apply Finset.sum_congr rfl
    intro l _
    apply spectral_pair
  have hsum : (∑ l, (B l).trace.re) = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, show ∑ l, B l = a.matrix from mass_sum a τ hc,
      a.normalized, Complex.one_re]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hag, hsum, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Matrix.mul_sum] at hh
  change _ ≤ (a.matrix * (∑ l, Q l * P l * Q l)).trace.re
  linarith only [hh]

private theorem smul_spectral (U : unitary (Mat d)) (r : ℝ) (f : d → ℝ) :
    r • spectral U f = spectral U (fun i => r * f i) := by
  have h : r • Matrix.diagonal (fun i => (f i : ℂ)) =
      Matrix.diagonal (fun i => ((r*f i : ℝ) : ℂ)) := by
    ext i j : 1
    by_cases h : i=j <;> simp [h, Matrix.smul_apply, Complex.real_smul]
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, h]

omit [Fintype L] in
private theorem window_eq_cfc (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    window a τ l = cfc (bit τ l) a.matrix := by
  rw [a.positive.isHermitian.cfc_eq]
  rfl

open Channels

/-- When every Kraus operator commutes with the output, its core fixes the
output spectral windows bimodularly. The matched-bin test obeys the packing
bound calculated from the two bins' eigenvalue endpoints. -/
theorem binned_core_packing {I : Type*} [Fintype I] (T : KrausChannel d d I)
    (a : DensityMatrix d) (τ υ : ℝ → Option L) (scale : L → ℝ) (cap : ℝ)
    (hs : ∀ l, 0 ≤ scale l) (hcap : 0 ≤ cap)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    (hlower : ∀ l i, τ (a.weights i) = some l → 1 ≤ scale l * a.weights i)
    (hupper : ∀ l j, υ ((T.output a).weights j) = some l → scale l * (T.output a).weights j ≤ cap) :
    T.map (binnedEffect a (T.output a) τ υ) ≤ cap • (1 : Mat d) := by
  let b := T.output a
  let P := window a τ
  let Q := window b υ
  have hQ (l : L) : (Q l)ᴴ = Q l := (Matrix.nonneg_iff_posSemidef.mp
    (window_effect b υ l).1).isHermitian.eq
  have hcomm (l : L) (k : I) : Commute (Q l) (T.kraus k) := by
    dsimp [Q]
    rw [window_eq_cfc]
    exact (hfix k).cfc_real _
  have bimodule (l : L) : T.map (Q l * P l * Q l) = Q l * T.map (P l) * Q l := by
    unfold KrausChannel.map
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    let V := T.kraus k
    have hc : Q l * V = V * Q l := (hcomm l k).eq
    have hd := congrArg Matrix.conjTranspose hc
    simp only [Matrix.conjTranspose_mul, hQ] at hd
    change V*(Q l * P l * Q l)*Vᴴ = Q l*(V*P l*Vᴴ)*Q l
    rw [show V*(Q l * P l * Q l)*Vᴴ = (V*Q l)*P l*(Q l*Vᴴ) by noncomm_ring, ← hc, ← hd]
    noncomm_ring
  have lo (l : L) : P l ≤ scale l • a.matrix := by
    rw [← spectral_weights a, smul_spectral]
    apply mono_spectral
    intro i
    by_cases h : τ (a.weights i) = some l
    · simpa [bit, h] using hlower l i h
    · simpa [bit, h] using mul_nonneg (hs l) (a.weights_nonneg i)
  have map_le (l : L) : T.map (P l) ≤ scale l • b.matrix := by
    have h := T.map_posSemidef _ (Matrix.le_iff.mp (lo l))
    change (T.linearMap (scale l • a.matrix-P l)).PosSemidef at h
    rw [map_sub, T.linearMap.map_smul_of_tower] at h
    exact h
  have hi (l : L) : Q l*(scale l • b.matrix)*Q l ≤ cap • Q l := by
    rw [← spectral_weights b, smul_spectral]
    dsimp only [Q, window]
    rw [m_spectral, m_spectral, smul_spectral]
    apply mono_spectral
    intro j
    by_cases h : υ (b.weights j) = some l
    · simpa [bit, h] using hupper l j h
    · simp [bit, h]
  change T.linearMap (∑ l, Q l*P l*Q l) ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ l, cap • Q l := by
      apply Finset.sum_le_sum
      intro l _
      change T.map (Q l * P l * Q l) ≤ _
      rw [bimodule]
      apply le_trans _ (hi l)
      have h := (Matrix.le_iff.mp (map_le l)).mul_mul_conjTranspose_same (Q l)
      simpa only [hQ, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] using h
    _ ≤ _ := by rw [← Finset.smul_sum]; exact smul_le_smul_of_nonneg_left (window_sum_le b υ) hcap

/-- The single-coordinate binary test, with the paper's packing factor
and the exact disagreement probability under the pair of eigenspaces.
The lower endpoints are positive and the log windows have width ω. -/
theorem binned_local_test {I : Type*} [Fintype I] (T : KrausChannel d d I)
    (a : DensityMatrix d) (τ υ : ℝ → Option L) (z : L → ℝ) (K ω : ℝ)
    (hK : 0 < K) (hz : ∀ l, 0 < z l)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    (hlower : ∀ l i, τ (a.weights i) = some l → K*z l ≤ a.weights i)
    (hupper : ∀ l j, υ ((T.output a).weights j) = some l → (T.output a).weights j ≤ Real.exp ω*z l) :
    let b := T.output a
    let P := binnedEffect a b τ υ
    0 ≤ P ∧ P ≤ 1 ∧ 1-2*(1-agreedMass a b τ υ) ≤ (a.matrix*P).trace.re ∧
      T.map P ≤ (K⁻¹ * Real.exp ω) • (1 : Mat d) := by
  refine ⟨(binned_effect_bounds a _ τ υ).1, (binned_effect_bounds a _ τ υ).2,
    binned_acceptance a _ τ υ hc, ?_⟩
  apply binned_core_packing T a τ υ (fun l => (K*z l)⁻¹) _ (fun l => (inv_pos.mpr (mul_pos hK (hz l))).le)
    (mul_nonneg (inv_nonneg.mpr hK.le) (Real.exp_pos _).le) hfix
  · intro l i h
    rw [inv_mul_eq_div, one_le_div (mul_pos hK (hz l))]
    exact hlower l i h
  · intro l j h
    rw [inv_mul_eq_div, div_le_iff₀ (mul_pos hK (hz l))]
    calc
      _ ≤ Real.exp ω * z l := hupper l j h
      _ = _ := by field_simp

end Nonadditivity.Affinity
