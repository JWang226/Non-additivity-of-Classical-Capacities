import CapacityGap.NonadditiveEntropy
import CapacityGap.NonadditiveScalingDPI
import CapacityGap.NonadditiveSeparation
import CapacityGap.NonadditiveRealization
import CapacityGap.NonadditiveTypicalClaim
import CapacityGap.NonadditiveScalingFormClaim

/-! Qubit bounds for every individual alternating form satisfying the
supplement's rate estimates, at any even coordinate count. -/

noncomputable section
namespace Nonadditivity.NonadditiveScaling

open Channels ActualConsequences NonadditiveEntropy RandomForm
open scoped Matrix ComplexConjugate

variable {p m : ℕ} [Fact p.Prime]
local notation "V" => Fin m → ZMod p
local notation "D" => Fin (p^(m/2))

/-- The same coefficient applies at every size at fixed prime and shortfall. -/
def qubitCoefficient (p : ℕ) (τ : ℝ) : ℝ :=
  (τ/(2*Real.log 2)) / Scalar.log2 (2*p*(p-1) : ℕ)

private theorem p_le_outputBase (p : ℕ) [Fact p.Prime] : p ≤ 2*p*(p-1) := by
  have two := (Fact.out : p.Prime).two_le
  exact (show p ≤ 2*p by omega).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem qubitCoefficient_pos (p : ℕ) [Fact p.Prime] {τ : ℝ} (hτ : 0 < τ) :
    0 < qubitCoefficient p τ := by
  have large := lt_of_lt_of_le (Fact.out : p.Prime).one_lt (p_le_outputBase p)
  exact div_pos (div_pos hτ (mul_pos (by norm_num) Scalar.log_two_pos))
    (div_pos (Real.log_pos (by exact_mod_cast large)) Scalar.log_two_pos)

private theorem dimension_power (n k : ℕ) :
    Scalar.log2 (n^k : ℕ) = (k : ℝ)*Scalar.log2 n := by
  unfold Scalar.log2
  rw [Nat.cast_pow, Real.log_pow]
  ring

/-- Each draw certified by the rate theorem gives all three extensive gaps on
its own channel pair. The coefficient depends only on the prime and shortfall. -/
theorem gaps_of_form_rates (hm : Even m) (big : 10^8 ≤ Real.log (p : ℝ))
    {form : UpperPairs (Fin m) → ZMod p} {τ : ℝ} (positive : 0 < τ)
    (rates : Dilation.FormRates p m τ form) :
    FormQubitGaps p m (qubitCoefficient p τ) form := by
  let h := Nat.sqrt p
  let l := ((p : ℝ)-h)/((p : ℝ)+(h : ℝ)^2-2*h)
  let q := 2*p*(p-1)
  let η := τ/(2*Real.log 2)
  let c := qubitCoefficient p τ
  have hh : 0 < h := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨W, v, zero, prod, adj, tr, dual, U, hU, P, Q, kp, kq, _, _, _, _, joint, bell⟩ := rates
  have product (a b : V) : (U a : Matrix D D ℂ) * (U b : Matrix D D ℂ) =
      ZMod.stdAddChar (alternating form (v a) (v b)/2) • (U (a+b) : Matrix D D ℂ) := by
    rw [hU, hU, hU, map_add]
    exact prod _ _
  have trace (a : V) : (U a : Matrix D D ℂ).trace = if a=0 then (Fintype.card D : ℂ) else 0 := by
    rw [hU, tr]
    by_cases eq : a=0
    · simp [eq]
    · simp only [if_neg eq, if_neg (v.map_ne_zero_iff.mpr eq)]
  let phase (a b : V) := ZMod.stdAddChar (alternating form (v a) (v b)/2)
  have unit (a b : V) : Complex.normSq (phase a b) = 1 := by
    simp [phase, ZMod.stdAddChar_apply, Complex.normSq_eq_norm_sq]
  let B : ErrorBasis D V := {
    U := U
    index := Fintype.equivOfCardEq ((Fintype.card_prod D D).trans (Dilation.word_card p m hm).symm)
    orth := by
      intro a b
      by_cases eq : a=b
      · subst b
        have self : (U a : Matrix D D ℂ)ᴴ * U a = 1 := Unitary.coe_star_mul_self (U a)
        simp [self]
      · have ha : (U a : Matrix D D ℂ)ᴴ = U (-a) := by rw [hU, hU, map_neg, adj]
        rw [if_neg eq, ha, product, Matrix.trace_smul, trace, if_neg (fun e => eq (neg_add_eq_zero.mp e))]
        simp }
  have comm : CommutesUpToPhase B := by
    intro x a
    refine ⟨phase x a * conj (phase a x), by simp [Complex.normSq_mul, unit], ?_⟩
    change (U x : Matrix D D ℂ)*U a = _ • ((U a : Matrix D D ℂ)*U x)
    rw [product x a, product a x, add_comm a x, smul_smul]
    change _ = ((phase x a * conj (phase a x)) * phase a x) • _
    have cancel : conj (phase a x) * phase a x = 1 := by
      rw [mul_comm, Complex.mul_conj, unit]; norm_num
    rw [mul_assoc, cancel, mul_one]
  let params := Classical.choice (QualitativeParameters.bounds p big)
  have hl : params.l = l := by rw [params.l_eq, params.root_eq]
  have lo : 0 ≤ l := hl ▸ (by linarith only [params.retention_lo] : 0 ≤ params.l)
  have hi : l ≤ 1 := hl ▸ (by linarith only [params.retention_hi] : params.l ≤ 1)
  have eqP : P = Flagged.maskChannel l lo hi U := by
    apply KrausChannel.ext
    funext k
    ext ⟨b,i⟩ j : 1
    rw [kp]
    simp only [Flagged.maskChannel, Flagged.independentChannel, TensorFlags.flagged_kraus]
    rfl
  have eqQ : Q = Dilation.partner hh U := by
    apply KrausChannel.ext
    funext k
    ext ⟨b,i⟩ j : 1
    rw [kq]
    simp only [Dilation.partner, SubsetCapacity.pairChannel, TensorFlags.flagged_kraus, SubsetCapacity.prob]
    rfl
  subst P Q
  let P := Flagged.maskChannel l lo hi U
  let Q := Dilation.partner hh U
  let T := FiniteQuantumChannel.ofKraus P
  let S := FiniteQuantumChannel.ofKraus Q
  let J := FiniteQuantumChannel.ofKraus (P.tensor Q)
  have mask : Covariant P B (flaggedAction (Fin m → Bool) B) := by apply flagged_covariant B comm
  have dil : Covariant Q B.conjugate (flaggedAction (Fin m → (ZMod p)ˣ) B.conjugate) := by
    apply flagged_covariant B.conjugate comm.conjugate
  have ent := minimumEntropy_gap mask dil
  have margin : T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*η ≤ J.chi := by
    simpa only [η, mul_div_assoc] using joint.trans bell
  obtain ⟨din, dout⟩ := Dilation.register_dimensions p m hm
  have iSize : Scalar.log2 (Fintype.card J.Input) = (m:ℝ)*Scalar.log2 p := by
    rw [show Fintype.card J.Input = p^m from din, dimension_power]
  have oSize : Scalar.log2 (Fintype.card J.Output) = (m:ℝ)*Scalar.log2 q := by
    rw [show Fintype.card J.Output = q^m from dout, dimension_power]
  have qpos : 0 < Scalar.log2 q :=
    div_pos (Real.log_pos (by exact_mod_cast ((Fact.out : p.Prime).one_lt.trans_le (p_le_outputBase p))))
      Scalar.log_two_pos
  have order : Scalar.log2 (Fintype.card J.Input) ≤ Scalar.log2 (Fintype.card J.Output) := by
    rw [iSize, oSize]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.log_le_log (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (Nat.cast_le.mpr (p_le_outputBase p)))
      Scalar.log_two_pos.le) (Nat.cast_nonneg m)
  have scale : c * Scalar.log2 (Fintype.card J.Output) = (m:ℝ)*η := by
    rw [oSize]
    change (η / Scalar.log2 q) * _ = _
    field_simp [qpos.ne']
  have extensive (z : ℝ) (low : (m:ℝ)*η ≤ z) (up : z ≤ J.regularizedHolevo) :
      (c*Scalar.log2 (Fintype.card J.Input) ≤ z ∧ c*Scalar.log2 (Fintype.card J.Output) ≤ z) ∧
        (z ≤ Scalar.log2 (Fintype.card J.Input) ∧ z ≤ Scalar.log2 (Fintype.card J.Output)) :=
    ⟨⟨(mul_le_mul_of_nonneg_left order (qubitCoefficient_pos p positive).le).trans (scale.le.trans low),
      scale.le.trans low⟩, up.trans (regularized_le_input J), up.trans J.regularizedHolevo_le_log_output_dim⟩
  have capGap := extensive (J.regularizedHolevo - T.regularizedHolevo - S.regularizedHolevo)
    (by linarith only [margin, J.chi_le_regularizedHolevo])
    (by linarith only [T.regularizedHolevo_nonneg, S.regularizedHolevo_nonneg])
  have holGap := extensive (J.chi-T.chi-S.chi)
    (by linarith only [margin, T.chi_le_regularizedHolevo, S.chi_le_regularizedHolevo])
    (by linarith only [J.chi_le_regularizedHolevo, T.chi_nonneg, S.chi_nonneg])
  have eqEntropy : J.chi-T.chi-S.chi =
      (P.minimumEntropy+Q.minimumEntropy-(P.tensor Q).minimumEntropy)/Real.log 2 := ent.trans (by
        dsimp only [minimumEntropyBits]; ring)
  exact ⟨W, v, zero, prod, adj, tr, dual, U, hU, P, Q, kp, kq, din, dout, eqEntropy,
    capGap, holGap, eqEntropy ▸ holGap⟩

end Nonadditivity.NonadditiveScaling
