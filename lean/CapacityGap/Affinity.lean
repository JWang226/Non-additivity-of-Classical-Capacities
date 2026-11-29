import CapacityGap.Flagged
import Nonadditivity.AdjointPurity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ

abbrev basis (a : DensityMatrix d) := a.positive.isHermitian.eigenvectorUnitary

/-- A real-valued spectral multiplier in the physical eigenbasis. -/
def spectral (U : unitary (Mat d)) (f : d → ℝ) : Mat d :=
  Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i => (f i : ℂ))

def root (a : DensityMatrix d) : Mat d := spectral (basis a) (fun i => Real.sqrt (a.weights i))
def logState (a : DensityMatrix d) : Mat d := spectral (basis a) (Real.log ∘ a.weights)
/-- Umegaki trace formula in nats; its use below requires support inclusion. -/
def relativeEntropy (a b : DensityMatrix d) : ℝ :=
  (a.matrix * (logState a - logState b)).trace.re

theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm

theorem spectral_psd (U : unitary (Mat d)) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectral U f).PosSemidef := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (f i : ℂ)
  exact_mod_cast hf i

theorem root_psd (a : DensityMatrix d) : (root a).PosSemidef :=
  spectral_psd _ _ (fun _ => Real.sqrt_nonneg _)

theorem root_sq (a : DensityMatrix d) : root a * root a = a.matrix := by
  unfold root spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, ← spectral_weights a]
  apply congrArg (Unitary.conjStarAlgAut ℂ _ _)
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (a.weights_nonneg i)]

/-- The overlap of the two actual ONBs, including degeneracies as separate basis indices. -/
def mix (U V : unitary (Mat d)) (i j : d) : ℝ :=
  Complex.normSq (((star U * V : unitary (Mat d)) : Mat d) i j)

theorem mix_row (U V : unitary (Mat d)) (i : d) : ∑ j, mix U V i j = 1 := by
  let B := star U * V
  have h := congrArg (fun A : Mat d => A i i) (Unitary.coe_mul_star_self B)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj, Matrix.one_apply_eq] at h
  unfold mix
  change (∑ j, Complex.normSq ((B : Mat d) i j)) = 1
  exact_mod_cast h

theorem spectral_pair (U V : unitary (Mat d)) (f g : d → ℝ) :
    (spectral U f * spectral V g).trace.re = ∑ i, ∑ j, f i * g j * mix U V i j := by
  let F : Mat d := Matrix.diagonal fun i => (f i : ℂ)
  let G : Mat d := Matrix.diagonal fun i => (g i : ℂ)
  let B := star U * V
  have hcyc : (spectral U f * spectral V g).trace = (F * (B : Mat d) * G * (star B : unitary (Mat d))).trace := by
    unfold spectral
    simp only [Unitary.conjStarAlgAut_apply, B, F, G, Submonoid.coe_mul, star_mul, star_star,
      Unitary.coe_star, Matrix.mul_assoc]
    rw [← Matrix.trace_mul_cycle']
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply (M := F * (B : Mat d) * G), F, G, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Unitary.coe_star, Matrix.star_apply, Complex.re_sum, mix]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (((f i : ℂ) * (B : Mat d) i j * (g j : ℂ)) * star ((B : Mat d) i j)).re = _
  rw [show (((f i : ℂ) * (B : Mat d) i j * (g j : ℂ)) * star ((B : Mat d) i j)) =
    (f i : ℂ) * (g j : ℂ) * ((B : Mat d) i j * conj ((B : Mat d) i j)) by rw [Complex.star_def]; ring]
  simp [Complex.mul_conj, ← Complex.ofReal_mul, B]

theorem same_log (a : DensityMatrix d) :
    (a.matrix * logState a).trace.re = ∑ i, a.weights i * Real.log (a.weights i) := by
  conv_lhs => rw [← spectral_weights a]
  unfold logState spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    show star (basis a : Mat d) * (basis a : Mat d) = 1 from Unitary.coe_star_mul_self _,
    Matrix.one_mul, Matrix.trace_diagonal]
  simp [← Complex.ofReal_mul]

/-- Spectral-pair representation of the true matrix relative entropy. -/
theorem relativeEntropy_pairs (a b : DensityMatrix d) :
    relativeEntropy a b = ∑ i, ∑ j, (a.weights i * mix (basis a) (basis b) i j) *
      (Real.log (a.weights i) - Real.log (b.weights j)) := by
  rw [relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, same_log]
  have hcross := spectral_pair (basis a) (basis b) a.weights (Real.log ∘ b.weights)
  rw [spectral_weights] at hcross
  change (_ - (a.matrix * spectral (basis b) (Real.log ∘ b.weights)).trace.re) = _
  rw [hcross, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => lhs; rw [← mul_one (a.weights i * _), ← mix_row (basis a) (basis b) i, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply]
  ring


/-- Spectral affinity for arbitrary density matrices whose positive eigenmasses
are supported on the second state. Both logarithms are the actual matrix logs
on support, with the standard zero extension. -/
theorem jensen_affinity (a b : DensityMatrix d)
    (hsupp : ∀ i j, 0 < a.weights i → b.weights j = 0 → mix (basis a) (basis b) i j = 0) :
    Real.exp (-(relativeEntropy a b)/2) ≤ (root a * root b).trace.re := by
  let μ (t : d × d) := a.weights t.1 * mix (basis a) (basis b) t.1 t.2
  let L (t : d × d) := (Real.log (b.weights t.2) - Real.log (a.weights t.1))/2
  have hμ : (∑ t, μ t) = 1 := by
    simp only [Fintype.sum_prod_type, μ, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have hmean : (∑ t, μ t * L t) = -relativeEntropy a b / 2 := by
    rw [relativeEntropy_pairs, Fintype.sum_prod_type]
    simp only [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [μ, L]
    ring
  have hexp := convexOn_exp.map_sum_le (t := Finset.univ) (p := L)
    (w := μ) (fun t _ => mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)) hμ
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, hmean] at hexp
  apply hexp.trans_eq
  rw [root, root, spectral_pair, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (a.weights i * mix (basis a) (basis b) i j) *
    Real.exp ((Real.log (b.weights j) - Real.log (a.weights i))/2) = _
  by_cases ha : a.weights i = 0
  · simp [ha]
  have hap := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm ha)
  by_cases hb : b.weights j = 0
  · simp [hsupp i j hap hb]
  have hbp := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hb)
  rw [Real.exp_half, Real.exp_sub, Real.exp_log hbp, Real.exp_log hap,
    Real.sqrt_div (b.weights_nonneg _)]
  field_simp [(Real.sqrt_pos.2 hap).ne']
  rw [← Real.sq_sqrt (a.weights_nonneg i)]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

private def vec (A : Mat d) : EuclideanSpace ℂ (d × d) := toLp 2 (Flagged.bellAmplitude A)
omit [DecidableEq d] in
private theorem vec_pair (A B : Mat d) : ⟪vec A,vec B⟫_ℂ = (Aᴴ * B).trace := by
  unfold vec
  rw [EuclideanSpace.inner_toLp_toLp, ← Flagged.bell_overlap]
  simp [dotProduct, mul_comm]

omit [DecidableEq d] in
private theorem vec_sq (A : Mat d) : ‖vec A‖^2 = (Aᴴ * A).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, vec_pair]
  rfl

omit [DecidableEq d] in
private theorem cs (A B : Mat d) : (Aᴴ * B).trace.re ≤ ‖vec A‖ * ‖vec B‖ := by
  rw [← vec_pair]
  exact re_inner_le_norm (𝕜 := ℂ) (vec A) (vec B)

theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr

private theorem effect_sq {P : Mat d} (h : 0 ≤ P) (h1 : P ≤ 1) : P * P ≤ P := by
  let A := CFC.sqrt P
  have hs : Aᴴ = A := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  have hsq : A*A=P := CFC.sqrt_mul_sqrt_self P h
  have ht := (Matrix.le_iff.mp h1).conjTranspose_mul_mul_same A
  have he : Aᴴ * (1-P) * A = P-P*P := by rw [hs, ← hsq]; noncomm_ring
  rw [he] at ht
  exact ht

omit [DecidableEq d] in
private theorem sandwich_trace (A B : Mat d) : (A*B*(B*A)).trace = (B*B*(A*A)).trace := by
  rw [show A*B*(B*A)=A*(B*B*A) by noncomm_ring, Matrix.trace_mul_comm A]
  congr 1
  noncomm_ring

/-- The gentle step in the affinity estimate, on actual matrices in arbitrary dimension.
X,Y are the positive square roots of two trace-one states. -/
theorem gentle (X Y P : Mat d) (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hX1 : (X*X).trace = 1) (hY1 : (Y*Y).trace = 1)
    (hP : 0 ≤ P) (hP1 : P ≤ 1) :
    (X*Y).trace.re ≤ Real.sqrt (P*Y*P*Y).trace.re + 2 * Real.sqrt (1 - (X*X*P).trace.re) := by
  let Q := CFC.sqrt P
  let J := 1-Q
  have hx := hX.isHermitian.eq
  have hy := hY.isHermitian.eq
  have hq0 : 0 ≤ Q := CFC.sqrt_nonneg P
  have hsq : Q*Q = P := CFC.sqrt_mul_sqrt_self P hP
  have hq1 : Q ≤ 1 := by
    apply (CFC.le_one_iff (R := ℝ) Q).mpr
    intro x hx
    have hh := spectrum.pow_mem_pow Q 2 hx
    rw [pow_two Q, hsq] at hh
    nlinarith only [(CFC.le_one_iff (R := ℝ) P).mp hP1 _ hh, sq_nonneg (x-1)]
  have hq := (Matrix.nonneg_iff_posSemidef.mp hq0).isHermitian.eq
  have hj : Jᴴ = J := by simp [J, hq]
  have hjj : J*J ≤ 1-P := by
    have hle : Q*Q ≤ Q := effect_sq hq0 hq1
    have hjle := effect_sq (sub_nonneg.mpr hq1) (sub_le_self (1 : Mat d) hq0)
    exact hjle.trans (sub_le_sub_left (hsq ▸ hle) 1)
  have hxx : (X*X).PosSemidef := by simpa only [hx] using Matrix.posSemidef_conjTranspose_mul_self X
  have hyy : (Y*Y).PosSemidef := by simpa only [hy] using Matrix.posSemidef_conjTranspose_mul_self Y
  let δ := 1-(X*X*P).trace.re
  have hδ : (X*X*(1-P)).trace.re = δ := by simp [Matrix.mul_sub, hX1, δ]
  have bounds : ‖vec (J*X)‖ ≤ Real.sqrt δ ∧ ‖vec (X*J)‖ ≤ Real.sqrt δ := by
    have hcommon : (X*X*(J*J)).trace.re ≤ δ := hδ ▸ trace_mono (X*X) hxx hjj
    have h₁ : ‖vec (J*X)‖^2 ≤ δ := by
      rw [vec_sq, Matrix.conjTranspose_mul, hx, hj, sandwich_trace, Matrix.trace_mul_comm]
      exact hcommon
    have h₂ : ‖vec (X*J)‖^2 ≤ δ := by
      rw [vec_sq, Matrix.conjTranspose_mul, hx, hj, sandwich_trace]
      exact hcommon
    exact ⟨(Real.le_sqrt_of_sq_le h₁), (Real.le_sqrt_of_sq_le h₂)⟩
  have hnX : ‖vec X‖=1 := by
    have h := vec_sq X
    rw [hx, hX1, Complex.one_re] at h
    nlinarith [norm_nonneg (vec X)]
  have hnY : ‖vec Y‖=1 := by
    have h := vec_sq Y
    rw [hy, hY1, Complex.one_re] at h
    nlinarith [norm_nonneg (vec Y)]
  have hnYQ : ‖vec (Y*Q)‖ ≤ 1 := by
    have ht := trace_mono _ hyy hP1
    rw [Matrix.mul_one, hY1, Complex.one_re] at ht
    have hh := vec_sq (Y*Q)
    rw [Matrix.conjTranspose_mul, hy, hq, sandwich_trace, hsq] at hh
    nlinarith
  have h₁ := cs (X*J) Y
  rw [Matrix.conjTranspose_mul, hx, hj, hnY, mul_one] at h₁
  have h₂ := cs (J*X) (Y*Q)
  rw [Matrix.conjTranspose_mul, hx, hj] at h₂
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left hnYQ (norm_nonneg _))
  rw [mul_one] at h₂'
  have h₃ := cs X (Q*Y*Q)
  rw [hx, hnX, one_mul] at h₃
  have hnorm : ‖vec (Q*Y*Q)‖ = Real.sqrt (P*Y*P*Y).trace.re := by
    rw [← Real.sqrt_sq (norm_nonneg (vec (Q*Y*Q))), vec_sq]
    congr 2
    simp only [Matrix.conjTranspose_mul, hq, hy]
    rw [show Q*(Y*Q)*(Q*Y*Q) = Q*(Y*(Q*Q)*Y)*Q by noncomm_ring, Matrix.trace_mul_cycle]
    simp [← Matrix.mul_assoc, hsq]
  rw [hnorm] at h₃
  have total : (X*Y).trace = (J*X*Y).trace + (X*J*(Y*Q)).trace + (X*(Q*Y*Q)).trace := by
    have rot (A : Mat d) : (A*(Y*Q)).trace=(Q*A*Y).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [rot, show X*(Q*Y*Q)=(X*Q)*(Y*Q) by noncomm_ring, rot, ← Matrix.trace_add, ← Matrix.trace_add]
    congr 1
    dsimp [J]
    noncomm_ring
  have hh := congrArg Complex.re total
  simp only [Complex.add_re] at hh
  linarith only [hh, h₁, h₂', h₃, bounds.1, bounds.2]

/-- Loewner domination excludes all spectral pairs with positive numerator
and zero denominator. Multiplicities and both kernels are allowed. -/
theorem kernel_orthogonality_of_le (a b : DensityMatrix d) {K : ℝ}
    (hdom : a.matrix ≤ K • b.matrix) (i j : d)
    (ha : 0 < a.weights i) (hb : b.weights j = 0) : mix (basis a) (basis b) i j = 0 := by
  let e (k : d) : ℝ := if k=j then 1 else 0
  let D := spectral (basis b) e
  have hD : D.PosSemidef := spectral_psd _ e (fun k => by simp [e]; split <;> norm_num)
  have hmono := trace_mono _ hD hdom
  rw [Matrix.mul_smul, Matrix.trace_smul] at hmono
  have haD : (D*a.matrix).trace.re = ∑ k, a.weights k * mix (basis a) (basis b) k j := by
    rw [Matrix.trace_mul_comm]
    have hh := spectral_pair (basis a) (basis b) a.weights e
    rw [spectral_weights] at hh
    simpa [D, e, mul_ite, ite_mul] using hh
  have hbD : (D*b.matrix).trace = 0 := by
    conv_lhs => rw [← spectral_weights b]
    unfold D spectral
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have hz : (fun k => (e k : ℂ) * (b.weights k : ℂ)) = 0 := by
      funext k
      by_cases h : k=j <;> simp_all [e]
    rw [hz, Matrix.diagonal_zero', map_zero, Matrix.trace_zero]
  rw [haD, hbD, smul_zero] at hmono
  have ht : (a.weights i * mix (basis a) (basis b) i j) ≤ 0 :=
    (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => mul_nonneg
      (a.weights_nonneg k) (show 0 ≤ mix (basis a) (basis b) k j from Complex.normSq_nonneg _)) (Finset.mem_univ i)).trans hmono
  exact le_antisymm (nonpos_of_mul_nonpos_right ht ha) (Complex.normSq_nonneg _)


theorem root_eq_cfc (a : DensityMatrix d) : root a = CFC.sqrt a.matrix := by
  have h := CFC.sqrt_mul_self (root a) (root_psd a).nonneg
  rw [root_sq] at h
  exact h.symm

/-- The accepted effect transports the local Umegaki affinity to a quadratic
test on the second state with an error independent of the dimension. -/
theorem effect_affinity (a b : DensityMatrix d) (P : Mat d) {K : ℝ}
    (hdom : a.matrix ≤ K • b.matrix) (hP : 0 ≤ P) (hP1 : P ≤ 1) :
    Real.exp (-relativeEntropy a b) - 4*Real.sqrt (1-(a.matrix*P).trace.re) ≤
      (P*CFC.sqrt b.matrix*P*CFC.sqrt b.matrix).trace.re := by
  let X := root a
  let Y := root b
  let e := Real.exp (-relativeEntropy a b / 2)
  let δ := 1-(a.matrix*P).trace.re
  let F := (P*Y*P*Y).trace.re
  have h₁ : e ≤ (X*Y).trace.re := jensen_affinity a b (kernel_orthogonality_of_le a b hdom)
  have h₂ : (X*Y).trace.re ≤ Real.sqrt F + 2*Real.sqrt δ := by
    have hh := gentle X Y P (root_psd a) (root_psd b)
      (by rw [show X*X = a.matrix from root_sq a, a.normalized])
      (by rw [show Y*Y = b.matrix from root_sq b, b.normalized]) hP hP1
    simpa only [X, Y, root_sq, δ, F] using hh
  have hn (c : DensityMatrix d) : ‖vec (root c)‖ = 1 := by
    have h := vec_sq (root c)
    rw [(root_psd c).isHermitian.eq, root_sq, c.normalized, Complex.one_re] at h
    nlinarith [norm_nonneg (vec (root c))]
  have hle : e ≤ 1 := by
    have h := cs X Y
    rw [(root_psd a).isHermitian.eq, hn a, hn b, one_mul] at h
    exact h₁.trans h
  have hFn : 0 ≤ F := by
    have he := (root_psd b).mul_mul_conjTranspose_same P
    rw [(Matrix.nonneg_iff_posSemidef.mp hP).isHermitian.eq] at he
    exact (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg he (root_psd b))).1
  have hepos : 0 ≤ e := (Real.exp_pos _).le
  have hexp : Real.exp (-relativeEntropy a b) = e^2 := by
    dsimp [e]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← root_eq_cfc b, hexp]
  change e^2 - 4*Real.sqrt δ ≤ F
  by_cases hr : Real.sqrt F ≤ e
  · have hd : e-Real.sqrt F ≤ 2*Real.sqrt δ := by linarith only [h₁.trans h₂]
    have hmul := mul_le_mul hd (show e+Real.sqrt F ≤ 2 by linarith only [hle, hr])
      (add_nonneg hepos (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.sqrt_nonneg δ))
    nlinarith only [hmul, Real.sq_sqrt hFn]
  · nlinarith only [pow_le_pow_left₀ hepos (le_of_not_ge hr) 2, Real.sq_sqrt hFn, Real.sqrt_nonneg δ]

/-- The support hypothesis in the affinity bound holds after averaging unitary
conjugates whenever one branch is the identity. -/
theorem le_card_smul_twirl {T : Type*} [Fintype T] [Nonempty T] (a b : DensityMatrix d)
    (U : T → unitary (Mat d)) (j : T) (hid : U j = 1)
    (havg : b.matrix = (Fintype.card T : ℝ)⁻¹ •
      (∑ k, (U k : Mat d) * a.matrix * (U k : Mat d)ᴴ)) :
    a.matrix ≤ (Fintype.card T : ℝ) • b.matrix := by
  rw [havg, smul_smul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := T)), one_smul]
  simpa only [hid, OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using
    Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
      (a.positive.mul_mul_conjTranspose_same (U k : Mat d)).nonneg) (Finset.mem_univ j)

/-- The Moore–Penrose inverse square root, assigning zero on the kernel. -/
def invRoot (b : DensityMatrix d) : Mat d :=
  spectral (basis b) (fun j => (Real.sqrt (b.weights j))⁻¹)

/-- The positive half moment of the log likelihood ratio under the
spectral-pair law of the two density matrices. -/
def halfMoment (a b : DensityMatrix d) : ℝ :=
  ∑ i, ∑ j, (a.weights i * mix (basis a) (basis b) i j) *
    Real.exp ((Real.log (a.weights i) - Real.log (b.weights j))/2)

/-- The order-two sandwiched collision quantity, finite on the supported
pair and with the inverse set to zero on zero eigenspaces. -/
def collision (a b : DensityMatrix d) : ℝ :=
  let B := root a * invRoot b * root a
  (B*B).trace.re

theorem positive_half_jensen (a b : DensityMatrix d) :
    Real.exp (relativeEntropy a b / 2) ≤ halfMoment a b := by
  let μ (t : d × d) := a.weights t.1 * mix (basis a) (basis b) t.1 t.2
  let L (t : d × d) := (Real.log (a.weights t.1) - Real.log (b.weights t.2))/2
  have hμ : (∑ t, μ t) = 1 := by
    simp only [Fintype.sum_prod_type, μ, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have hmean : (∑ t, μ t * L t) = relativeEntropy a b / 2 := by
    rw [relativeEntropy_pairs, Fintype.sum_prod_type]
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [μ, L]
    ring
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (p := L)
    (w := μ) (fun _ _ => mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)) hμ
    (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul, hmean, Fintype.sum_prod_type, μ, L, halfMoment] using h

/-- Hilbert–Schmidt Cauchy–Schwarz bounds the actual spectral-pair moment
by the sandwiched collision. No commutativity or invertibility is needed. -/
theorem positive_half_collision (a b : DensityMatrix d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    halfMoment a b ≤ Real.sqrt (collision a b) := by
  let X := root a
  let Z := invRoot b
  let B := X*Z*X
  have hX : Xᴴ = X := (root_psd a).isHermitian.eq
  have hZ : Zᴴ = Z := (spectral_psd (basis b) _ (fun j => inv_nonneg.mpr (Real.sqrt_nonneg (b.weights j)))).isHermitian.eq
  have hB : Bᴴ = B := by simp [B, hX, hZ, Matrix.mul_assoc]
  have hnX : ‖vec X‖=1 := by
    have h := vec_sq X
    rw [hX, show X*X = a.matrix from root_sq a, a.normalized, Complex.one_re] at h
    nlinarith only [h, norm_nonneg (vec X)]
  have hnB : ‖vec B‖ = Real.sqrt (collision a b) := by
    rw [← Real.sqrt_sq (norm_nonneg (vec B)), vec_sq, hB]
    rfl
  have hc := cs X B
  rw [hX, hnX, hnB, one_mul] at hc
  apply le_trans (le_of_eq _) hc
  let g (k : d) := a.weights k * Real.sqrt (a.weights k)
  have hprod : spectral (basis a) g = a.matrix * X := by
    conv_rhs => rw [← spectral_weights a]
    unfold X root spectral
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext k
    simp [g]
  have htr : (X*B).trace = ((a.matrix * X) * Z).trace := by
    rw [show X*B = (X*X*Z)*X by dsimp [B]; noncomm_ring, Matrix.trace_mul_comm _ X]
    rw [← root_sq a]
    change (X*(X*X*Z)).trace = (X*X*X*Z).trace
    simp only [Matrix.mul_assoc]
  rw [htr, ← hprod]
  change halfMoment a b = (spectral (basis a) g * spectral (basis b) _).trace.re
  rw [spectral_pair]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change a.weights i * mix (basis a) (basis b) i j *
    Real.exp ((Real.log (a.weights i) - Real.log (b.weights j))/2) =
      (a.weights i * Real.sqrt (a.weights i)) * (Real.sqrt (b.weights j))⁻¹ * _
  by_cases ha : a.weights i = 0
  · simp [ha]
  have hap := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm ha)
  by_cases hb : b.weights j = 0
  · simp [kernel_orthogonality_of_le a b hd i j hap hb]
  have hbp := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hb)
  rw [Real.exp_half, Real.exp_sub, Real.exp_log hap, Real.exp_log hbp,
    Real.sqrt_div (a.weights_nonneg _), div_eq_mul_inv]
  ring

end Nonadditivity.Affinity
