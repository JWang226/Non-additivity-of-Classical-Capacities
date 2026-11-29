import CapacityGap.RandomForm
import CapacityGap.Moment
import Nonadditivity.HaarMomentTail
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/

noncomputable section
namespace Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}

private abbrev V (p m : ℕ) := Fin m → ZMod p
private abbrev Form (p m : ℕ) := UpperPairs (Fin m) → ZMod p

private theorem alternating_add_right (J : Form p m) (x y z : V p m) :
    alternating J x (y + z) = alternating J x y + alternating J x z := by
  unfold alternating
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  ring

private theorem alternating_add_left (J : Form p m) (x y z : V p m) :
    alternating J (x + y) z = alternating J x z + alternating J y z := by
  unfold alternating
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  ring

private theorem alternating_sum (J : Form p m) (x : V p m) {I : Type*} (s : Finset I) (f : I → V p m) :
    alternating J x (∑ i ∈ s, f i) = ∑ i ∈ s, alternating J x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alternating]
  | insert i s hi ih => simp [hi, alternating_add_right, ih]

variable [NeZero p]

/-- Twisted left regular shift on the Hilbert space indexed by the displacement group. -/
def shift (J : Form p m) (v : V p m) : Matrix (V p m) (V p m) ℂ :=
  Matrix.of fun a b => if a = v + b then ZMod.stdAddChar (alternating J v b) else 0

private theorem shift_zero (J : Form p m) : shift J 0 = 1 := by
  ext a b
  simp [shift, alternating, Matrix.one_apply]

/-- The projective multiplication law in the ordinary matrix algebra. -/
theorem shift_mul (J : Form p m) (v w : V p m) :
    shift J v * shift J w = ZMod.stdAddChar (alternating J v w) • shift J (v + w) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (w + b)]
  · change (if a = v + (w + b) then _ else _) * (if w+b = w+b then _ else _) = _
    simp only [ite_true, Matrix.smul_apply, smul_eq_mul, shift, Matrix.of_apply]
    rw [add_assoc]
    split_ifs with h
    · rw [alternating_add_left, alternating_add_right, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    · simp
  · intro j _ hj
    simp [shift, hj]
  · simp

/-- The normalized regular trace is supported at the identity shift. -/
theorem trace_shift (J : Form p m) (v : V p m) :
    (shift J v).trace = if v = 0 then (Fintype.card (V p m) : ℂ) else 0 := by
  by_cases hv : v = 0
  · simp [hv, shift_zero]
  · have hn (i : V p m) : ¬ i = v + i := by
      intro h
      exact hv (add_right_cancel (b := i) (show v + i = 0 + i by simpa using h.symm))
    simp [Matrix.trace, Matrix.diag, shift, hn, hv]

/-- The Hermitian Weyl polynomial written in the finite regular representation. -/
def radialOperator (J : Form p m) (z : ℝ) : Matrix (V p m) (V p m) ℂ :=
  ∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) • shift J v

private def wordPhase {n : ℕ} (J : Form p m) (W : Fin n → V p m) : ZMod p :=
  ∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0

omit [NeZero p] in
private theorem wordPhase_cons {n : ℕ} (J : Form p m) (v : V p m) (W : Fin n → V p m) :
    wordPhase J (Fin.cons v W) = alternating J v (∑ t, W t) + wordPhase J W := by
  unfold wordPhase
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (fun t : Fin (n+1) => if (0 : Fin (n+1)) < t then _ else _)]
  simp only [lt_self_iff_false, if_false, Fin.succ_pos, if_true, Fin.cons_zero,
    Fin.cons_succ, zero_add, alternating_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp

private def wt {I : Type*} [Fintype I] {K : Type*} [Zero K] [DecidableEq K] (x : I → K) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]

private def wordTerm {n : ℕ} (J : Form p m) (U : V p m → Matrix d d ℂ) (z : ℂ) (W : Fin n → V p m) : Matrix d d ℂ :=
  ((∏ t, z ^ wt (W t)) * ZMod.stdAddChar (wordPhase J W)) • U (∑ t, W t)

omit [DecidableEq d] in
private theorem wordTerm_cons {n : ℕ} (J : Form p m) (U : V p m → Matrix d d ℂ)
    (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w)) (z : ℂ) (v : V p m) (W : Fin n → V p m) :
    wordTerm J U z (Fin.cons v W) = (z ^ wt v • U v) * wordTerm J U z W := by
  simp only [wordTerm, wordPhase_cons, Fin.sum_univ_succ (Fin.cons v W), Fin.cons_zero,
    Fin.cons_succ,
    AddChar.map_add_eq_mul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private theorem power_expansion (J : Form p m) (U : V p m → Matrix d d ℂ)
    (hzero : U 0 = 1) (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w))
    (z : ℝ) (n : ℕ) :
    (∑ v, (z : ℂ) ^ wt v • U v) ^ n = ∑ W : Fin n → V p m, wordTerm J U z W := by
  induction n with
  | zero =>
    simp [wordTerm, wordPhase, hzero]
  | succ n ih =>
    rw [pow_succ', ih]
    calc
      _ = ∑ v : V p m, ∑ W : Fin n → V p m, wordTerm J U z (Fin.cons v W) := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, wordTerm_cons J U hU, wt]
        exact Finset.sum_comm
      _ = _ := by
        rw [← Fintype.sum_prod_type']
        exact (Fin.consEquiv (fun _ : Fin (n+1) => V p m)).sum_comp (wordTerm J U (z : ℂ))

private theorem trace_formula (J : Form p m) (U : V p m → Matrix d d ℂ) [Nonempty d]
    (hzero : U 0 = 1) (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w))
    (htr : ∀ v, (U v).trace = if v = 0 then (Fintype.card d : ℂ) else 0) (z : ℝ) (n : ℕ) :
    ((∑ v, (z : ℂ) ^ wt v • U v) ^ n).trace / (Fintype.card d : ℂ) =
      ∑ W : Fin n → V p m, if ∑ t, W t = 0 then
        (∏ t, (z : ℂ) ^ wt (W t)) * ZMod.stdAddChar (wordPhase J W) else 0 := by
  rw [power_expansion J U hzero hU, Matrix.trace_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro W _
  by_cases h : ∑ t, W t = 0 <;>
    simp [wordTerm, Matrix.trace_smul, htr, h, smul_eq_mul]

end Representation

/-- Closed words contribute their ordered phases to the normalized trace;
open words contribute zero. -/
theorem normalized_trace_expansion (J : Form p m) (z : ℝ) (n : ℕ) :
    (radialOperator J z ^ n).trace / (Fintype.card (V p m) : ℂ) =
      ∑ W : Fin n → V p m, if ∑ t, W t = 0 then
        (∏ t, (z : ℂ) ^ (Finset.univ.filter (fun i => W t i ≠ 0)).card) *
          ZMod.stdAddChar (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0) else 0 :=
  trace_formula J _ (shift_zero J) (shift_mul J) (trace_shift J) z n

private def wordWeight {n : ℕ} (z : ℝ) (W : Fin n → V p m) : ℝ := ∏ t, z ^ wt (W t)

private theorem mean_trace {n : ℕ} (z : ℝ) :
    ((∑ J : Form p m, (radialOperator J z ^ n).trace / (Fintype.card (V p m) : ℂ)) /
      (Fintype.card (Form p m) : ℂ)).re =
      ∑ W : Fin n → V p m, if (∑ s, W s = 0) ∧ (∀ e, rowPairing W e = 0)
        then wordWeight z W else 0 := by
  classical
  simp_rw [normalized_trace_expansion]
  rw [Finset.sum_comm, Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro W _
  by_cases h : ∑ s, W s = 0
  · simp only [h, if_true, true_and]
    rw [← Finset.mul_sum, mul_div_assoc, average_alternating_word_phase]
    split_ifs <;> simp [wordWeight, wt, ← Complex.ofReal_pow, ← Complex.ofReal_prod]
  · simp [h]

omit [NeZero p] in
private theorem weight_transpose {n : ℕ} (z : ℝ) (W : Fin n → V p m) :
    wordWeight z W = ∏ i, z ^ wt (fun s => W s i) := by
  classical
  have he {I : Type} [Fintype I] (v : I → ZMod p) :
      z ^ wt v = ∏ i, if v i = 0 then 1 else z := by
    rw [wt, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    simp
  simp_rw [wordWeight, he]
  exact Finset.prod_comm

private def pairing {n : ℕ} (x y : Fin n → ZMod p) : ZMod p :=
  ∑ s, ∑ t, if s < t then x s * y t - x t * y s else 0

omit [NeZero p] in
private theorem row_conditions {n : ℕ} (W : Fin n → V p m) :
    (∀ e, rowPairing W e = 0) ↔ ∀ i j, pairing (fun s => W s i) (fun s => W s j) = 0 := by
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h ⟨(i,j), hij⟩
    · simp [pairing, mul_comm]
    · have hji := h ⟨(j,i), hij⟩
      change pairing (fun s => W s j) (fun s => W s i) = 0 at hji
      have hneg : pairing (fun s => W s i) (fun s => W s j) =
          -pairing (fun s => W s j) (fun s => W s i) := by
        simp only [pairing, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        split_ifs <;> ring
      rw [hneg, hji, neg_zero]
  · intro h e
    exact h e.val.1 e.val.2

/-- The expected normalized trace of the even power in the twisted regular
representation, for a uniform alternating form over `𝔽_p`. -/
theorem mean_regular_trace_bound {p : ℕ} [Fact p.Prime] (m b : ℕ) (z : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((∑ J : UpperPairs (Fin m) → ZMod p,
      (radialOperator J z ^ (2*b)).trace / (Fintype.card (Fin m → ZMod p) : ℂ)) /
      (Fintype.card (UpperPairs (Fin m) → ZMod p) : ℂ)).re ≤
      (p : ℝ) ^ ((2*b)*(2*b)) * (1 + ((p : ℝ) - 1) * z^2) ^ (b*m) := by
  rw [mean_trace]
  rw [← (Equiv.piComm (fun (_ : Fin m) (_ : Fin (2*b)) => ZMod p)).sum_comp]
  have same (X : Fin m → Fin (2*b) → ZMod p) :
      (if (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ∧
        (∀ e, rowPairing (fun s i => X i s) e = 0) then wordWeight z (fun s i => X i s) else 0) =
      (if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, pairing (X i) (X j) = 0) then
        ∏ i, z ^ wt (X i) else 0) := by
    have closed : (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ↔ ∀ i, ∑ s, X i s = 0 := by
      simp [funext_iff, Finset.sum_apply]
    simp only [closed, row_conditions, weight_transpose]
  change (∑ X : Fin m → Fin (2*b) → ZMod p,
    if (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ∧ (∀ e, rowPairing (fun s i => X i s) e = 0)
    then wordWeight z (fun s i => X i s) else 0) ≤ _
  simp_rw [same]
  simpa only [ZMod.card, wt, pairing] using RandomForm.surviving_array_weight (K := ZMod p) m b z hz0 hz1

private theorem shift_star (J : Form p m) (v : V p m) :
    (shift J v).conjTranspose = shift J (-v) := by
  ext a b
  change star (if b = v + a then _ else _) = _
  simp only [shift, Matrix.of_apply]
  by_cases h : b = v + a
  · subst b
    have hneg : alternating J (-v) (v + a) = -alternating J v a := by
      unfold alternating
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Pi.neg_apply, Pi.add_apply]
      ring
    simp only [ite_true, neg_add_cancel_left, hneg]
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  · have h' : ¬ a = -v + b := by
      intro ha
      apply h
      rw [ha, add_neg_cancel_left]
    simp [h, h']

/-- The radial operator is Hermitian at every real value of its parameter. -/
theorem radialOperator_hermitian (J : Form p m) (z : ℝ) : (radialOperator J z).IsHermitian := by
  unfold Matrix.IsHermitian radialOperator
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_pow, Complex.star_def,
    Complex.conj_ofReal, shift_star]
  have hwt (v : V p m) : wt (-v) = wt v := by simp [wt]
  change (∑ v : V p m, (z : ℂ)^wt v • shift J (-v)) = ∑ v, (z : ℂ)^wt v • shift J v
  have he := Equiv.sum_comp (Equiv.neg (V p m)) (fun v => (z : ℂ)^wt v • shift J v)
  simpa only [Equiv.neg_apply, hwt] using he

open scoped Matrix.Norms.L2Operator

/-- Finite-cardinality Markov estimate for the fraction of forms with a large
operator norm. The dimension cost `p^m` refers to the regular representation. -/
theorem fraction_large_regular_norm {p : ℕ} [Fact p.Prime] (m b : ℕ) (z T : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hT : 0 < T) :
    (((Finset.univ.filter (fun J : Form p m => T ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (Form p m)) ≤
      (p : ℝ)^m * ((p : ℝ)^((2*b)*(2*b)) * (1 + ((p : ℝ)-1)*z^2)^(b*m)) / T^(2*b) := by
  classical
  let q := 2*b
  let D := (Fintype.card (V p m) : ℝ)
  let F := (Fintype.card (Form p m) : ℝ)
  let bad := Finset.univ.filter (fun J : Form p m => T ≤ ‖radialOperator J z‖)
  have hF : 0 < F := by dsimp [F]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : D = (p : ℝ)^m := by simp [D, V, ZMod.card]
  have hMarkov : (bad.card : ℝ) * T^q ≤ ∑ J : Form p m, ((radialOperator J z)^q).trace.re := by
    calc
      _ = ∑ J ∈ bad, T^q := by simp
      _ ≤ ∑ J ∈ bad, ‖radialOperator J z‖^q := Finset.sum_le_sum
        (fun J hj => pow_le_pow_left₀ hT.le (Finset.mem_filter.mp hj).2 q)
      _ ≤ ∑ J : Form p m, ‖radialOperator J z‖^q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := Finset.sum_le_sum (fun J _ =>
        HaarMomentTail.norm_pow_le_trace_even _ (radialOperator_hermitian J z) b)
  have hMean := mean_regular_trace_bound (p := p) m b z hz0 hz1
  simp only [Complex.div_natCast_re, Complex.re_sum, ← Finset.sum_div] at hMean
  change (∑ J : Form p m, ((radialOperator J z)^q).trace.re) / D / F ≤ _ at hMean
  change (bad.card : ℝ) / F ≤ _
  apply (le_div_iff₀ (pow_pos hT q)).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ hF]
  have hbound := (div_le_iff₀ hD).mp ((div_le_iff₀ hF).mp hMean)
  rw [hd] at hbound
  linarith [hMarkov]

/-- A single alternating form controls the operator norms at every parameter in
an arbitrary finite grid, except for the stated fraction of forms. -/
theorem fraction_large_regular_norm_grid {p : ℕ} [Fact p.Prime] (d b : ℕ)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ 1) (R : ℝ) (hR : 0 < R) :
    (((Finset.univ.filter (fun J : Form p (2*d) => ∃ z ∈ Z,
      R * (1 + ((p : ℝ)-1)*z^2)^d ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (Form p (2*d))) ≤
      Z.card * ((p : ℝ)^(2*d + (2*b)*(2*b)) / R^(2*b)) := by
  classical
  let base (z : ℝ) := 1 + ((p : ℝ)-1)*z^2
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hpos (z : ℝ) : 0 < base z := by
    dsimp [base]
    linarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg z)]
  let bad (z : ℝ) := Finset.univ.filter (fun J : Form p (2*d) => R * (base z)^d ≤ ‖radialOperator J z‖)
  let F := (Fintype.card (Form p (2*d)) : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  let B := (p : ℝ)^(2*d + (2*b)*(2*b)) / R^(2*b)
  have oneBound (z : ℝ) (hz : z ∈ Z) : ((bad z).card : ℝ) / F ≤ B := by
    have h := fraction_large_regular_norm (p := p) (2*d) b z (R*(base z)^d)
      (hZ z hz).1 (hZ z hz).2 (mul_pos hR (pow_pos (hpos z) d))
    apply h.trans_eq
    change (p : ℝ)^(2*d) * ((p : ℝ)^((2*b)*(2*b)) * base z ^ (b * (2*d))) /
      (R * base z ^ d) ^ (2*b) = _
    rw [mul_pow, ← pow_mul, show b*(2*d)=d*(2*b) by ring, div_mul_eq_div_div]
    dsimp [B]
    rw [pow_add]
    field_simp [ne_of_gt (hpos z), ne_of_gt hR]
  have hunion : Finset.univ.filter (fun J : Form p (2*d) => ∃ z ∈ Z,
      R * (1 + ((p : ℝ)-1)*z^2)^d ≤ ‖radialOperator J z‖) = Z.biUnion bad := by
    ext J
    simp [bad, base]
  rw [hunion]
  change ((Z.biUnion bad).card : ℝ) / F ≤ (Z.card : ℝ) * B
  apply (div_le_iff₀ hF).mpr
  calc
    _ ≤ ∑ z ∈ Z, ((bad z).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s:=Z) (t:=bad))
    _ ≤ ∑ _z ∈ Z, B*F := Finset.sum_le_sum (fun z hz => (div_le_iff₀ hF).mp (oneBound z hz))
    _ = _ := by simp [mul_assoc]

section Physical
variable {p m : ℕ} [Fact p.Prime]
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- The physical doubled Weyl polynomial has the same normalized moments as
the twisted regular polynomial, at every order. The hypotheses are the usual
finite-dimensional Weyl multiplication, adjoint, and trace identities. -/
theorem doubled_trace_eq_regular (J : Form p m) (W : V p m → Matrix d d ℂ)
    (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
    (hmul : ∀ v w, W v * W w = ZMod.stdAddChar (alternating J v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v) = (W v)ᴴ)
    (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
    (z : ℝ) (n : ℕ) :
    ((∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
      ((W v) ⊗ₖ (W v)ᴴ)) ^ n).trace / (Fintype.card (d × d) : ℂ) =
      (radialOperator J z ^ n).trace / (Fintype.card (V p m) : ℂ) := by
  let U (v : V p m) := (W v) ⊗ₖ (W (-v))
  have hU0 : U 0 = 1 := by simp [U, hzero]
  have hU (v w : V p m) : U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w) := by
    have hJ : alternating J (-v) (-w) = alternating J v w := by simp [alternating]
    simp only [U, ← Matrix.mul_kronecker_mul, hmul, hJ, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, neg_add_rev, add_comm (-w) (-v)]
    rw [← AddChar.map_add_eq_mul, show alternating J v w / 2 + alternating J v w / 2 = alternating J v w by
      field_simp [h2]; ring]
  have htr (v : V p m) : (U v).trace = if v = 0 then (Fintype.card (d × d) : ℂ) else 0 := by
    by_cases h : v=0 <;> simp [U, Matrix.trace_kronecker, htrace, h]
  simp_rw [← hadj]
  rw [normalized_trace_expansion]
  exact trace_formula J U hU0 hU htr z n

private theorem trace_even_le_dim_norm {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    (A : Matrix a a ℂ) (h : A.IsHermitian) (b : ℕ) :
    (A^(2*b)).trace.re ≤ (Fintype.card a : ℝ) * ‖A‖^(2*b) := by
  letI : CStarAlgebra (Matrix a a ℂ) := { }
  let f : a → ℂ := fun i => (h.eigenvalues i : ℂ)
  have hn : ‖A‖ = ‖f‖ := by
    conv_lhs => rw [h.spectral_theorem]
    rw [StarAlgEquiv.norm_map, Matrix.l2_opNorm_diagonal]
    rfl
  rw [HaarMomentTail.trace_pow_re_eq_sum A h]
  calc
    _ ≤ ∑ _i : a, ‖A‖ ^ (2*b) := Finset.sum_le_sum (fun i _ => by
      have he : h.eigenvalues i ^ (2*b) = ‖f i‖^(2*b) := by simp [f, pow_mul, sq_abs]
      rw [he, hn]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f i) _)
    _ = _ := by simp

private theorem norm_le_of_normalized_even_moments {a c : Type*}
    [Fintype a] [DecidableEq a] [Nonempty a] [Fintype c] [DecidableEq c] [Nonempty c]
    (A : Matrix a a ℂ) (B : Matrix c c ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hmom : ∀ b : ℕ, (A^(2*b)).trace / (Fintype.card a : ℂ) = (B^(2*b)).trace / (Fintype.card c : ℂ)) :
    ‖A‖ ≤ ‖B‖ := by
  have ha : (0 : ℝ) < Fintype.card a := by positivity
  have hc : (0 : ℝ) < Fintype.card c := by positivity
  have bound (b : ℕ) : ‖A‖^(2*b) ≤ (Fintype.card a : ℝ) * ‖B‖^(2*b) := by
    have he := congrArg Complex.re (hmom b)
    simp only [Complex.div_natCast_re] at he
    have hu : (A^(2*b)).trace.re / Fintype.card a ≤ ‖B‖^(2*b) := by
      rw [he]
      exact (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using trace_even_le_dim_norm B hB b)
    exact (HaarMomentTail.norm_pow_le_trace_even A hA b).trans
      (by simpa only [mul_comm] using (div_le_iff₀ ha).mp hu)
  by_contra! hlt
  obtain ⟨x, hBx, hxA⟩ := exists_between hlt
  have hx : 0 < x := (norm_nonneg B).trans_lt hBx
  have hdiv : 1 < ‖A‖ / x := (one_lt_div hx).mpr hxA
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Fintype.card a : ℝ)
    (show 1 < (‖A‖ / x)^2 by nlinarith [sq_nonneg (‖A‖ / x - 1)])
  rw [← pow_mul, div_pow, lt_div_iff₀ (pow_pos hx _)] at hk
  exact (not_lt_of_ge ((bound k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hBx.le _) ha.le))) hk

/-- For the physical doubled Weyl operators the comparison with the regular
representation is equality of operator norms. No intertwiner is postulated. -/
theorem doubled_norm_eq_regular (J : Form p m) (W : V p m → Matrix d d ℂ)
    (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
    (hmul : ∀ v w, W v * W w = ZMod.stdAddChar (alternating J v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v) = (W v)ᴴ)
    (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
    (z : ℝ) :
    ‖∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
      ((W v) ⊗ₖ (W v)ᴴ)‖ = ‖radialOperator J z‖ := by
  let w (v : V p m) : ℝ := z ^ wt v
  have hw (v : V p m) : w (-v) = w v := by simp [w, wt]
  have hA := Moment.doubled_isHermitian w W hw hadj
  simp only [w, wt, Complex.ofReal_pow] at hA
  have hB := radialOperator_hermitian J z
  have ht := doubled_trace_eq_regular J W h2 hzero hmul hadj htrace z
  exact le_antisymm (norm_le_of_normalized_even_moments _ _ hA hB (fun b => ht (2*b)))
    (norm_le_of_normalized_even_moments _ _ hB hA (fun b => (ht (2*b)).symm))

end Physical

end Nonadditivity.RandomMoment
