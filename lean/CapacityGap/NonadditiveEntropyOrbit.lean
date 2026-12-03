import CapacityGap.BellDecode
import CapacityGap.FlagEntropy
import Nonadditivity.EntropyMixtures
import Nonadditivity.HolevoTensorSuperadditivity

/-! The Holevo quantity and minimum output entropy of a channel covariant
under a complete orthogonal family of input unitaries. -/

noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]

/-- A unitary error basis indexed by a finite label set, including its
dimension and unnormalized trace inner products. -/
structure ErrorBasis (d G : Type*) [Fintype d] [DecidableEq d] [DecidableEq G] where
  U : G → unitary (Matrix d d ℂ)
  index : d × d ≃ G
  orth : ∀ a b, ((U a : Matrix d d ℂ)ᴴ * (U b : Matrix d d ℂ)).trace =
    if a = b then (Fintype.card d : ℂ) else 0

namespace ErrorBasis

omit [Nonempty G] in
private theorem rows (B : ErrorBasis d G) (i j k l : d) :
    ∑ a, (B.U a : Matrix d d ℂ) i k * star ((B.U a : Matrix d d ℂ) j l) =
      if i = j ∧ k = l then (Fintype.card d : ℂ) else 0 := by
  let W := fun a => (B.U a : Matrix d d ℂ)
  let D := BellColumns.decoder W B.orth B.index
  let c := Real.sqrt (1 / (Fintype.card d : ℝ))
  have scalar : (c : ℂ) * (c : ℂ) = ((Fintype.card d : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have eq := congrArg (fun X : Matrix G G ℂ => X (B.index (i,k)) (B.index (j,l)))
    (Unitary.coe_mul_star_self D)
  change (∑ a, (D : Matrix G G ℂ) (B.index (i,k)) a *
    star ((D : Matrix G G ℂ) (B.index (j,l)) a)) = _ at eq
  simp only [D, BellColumns.decoder, Matrix.of_apply, Equiv.symm_apply_apply, BellColumns.amplitude,
    Pi.smul_apply, Flagged.bellAmplitude, smul_eq_mul, star_mul, Complex.star_def,
    Complex.conj_ofReal, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at eq
  have term (a : G) : ((c : ℂ) * W a i k) * (conj (W a j l) * (c : ℂ)) =
      ((Fintype.card d : ℂ))⁻¹ * (W a i k * conj (W a j l)) := by rw [← scalar]; ring
  change (∑ a, ((c : ℂ) * W a i k) * (conj (W a j l) * (c : ℂ))) = _ at eq
  simp_rw [term] at eq
  rw [← Finset.mul_sum] at eq
  have nonzero : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [← mul_assoc, nonzero, mul_ite] using congrArg ((Fintype.card d : ℂ) * ·) eq

/-- Twirling any input over the error basis produces the maximally mixed state. -/
theorem orbit_average (B : ErrorBasis d G) (ρ : DensityMatrix d) :
    DensityMatrix.mixture (fun _ : G => 1 / (Fintype.card G : ℝ)) (fun _ => by positivity)
      (by simp [Fintype.card_ne_zero]) (fun a => ρ.unitaryConjugate (B.U a)) = maximallyMixed d := by
  let W := fun a => (B.U a : Matrix d d ℂ)
  have sum (i j : d) :
      (∑ a, (W a * ρ.matrix * (W a)ᴴ) i j) =
        if i = j then (Fintype.card d : ℂ) else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    calc
      _ = ∑ l, ∑ k, ρ.matrix k l * (∑ a, W a i k * star (W a j l)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        simp_rw [show ∀ i j k l, (∑ a, W a i k * star (W a j l)) = _ from B.rows]
        by_cases h : i = j
        · simp only [h, true_and, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ← Finset.sum_mul]
          rw [show (∑ i, ρ.matrix i i) = 1 from ρ.normalized, one_mul]
        · simp [h]
  have card : (Fintype.card G : ℂ) = (Fintype.card d : ℂ)^2 := by
    exact_mod_cast (by simpa [Fintype.card_prod, pow_two] using (Fintype.card_congr B.index).symm :
      Fintype.card G = Fintype.card d ^ 2)
  apply DensityMatrix.ext
  ext i j : 1
  change (∑ a, ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
      (W a * ρ.matrix * (W a)ᴴ)) i j = _
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum, maximallyMixed,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Matrix.one_apply, card]
  split_ifs <;> simp [Fintype.card_ne_zero, pow_two]

def tensor (B : ErrorBasis d G) (C : ErrorBasis e H) : ErrorBasis (d × e) (G × H) where
  U a := BellTensor.tensorUnitary (B.U a.1) (C.U a.2)
  index := (Equiv.prodProdProdComm d e d e).trans (B.index.prodCongr C.index)
  orth := by
    rintro ⟨a,b⟩ ⟨c,f⟩
    change (((B.U a : Matrix d d ℂ) ⊗ₖ (C.U b : Matrix e e ℂ))ᴴ *
      ((B.U c : Matrix d d ℂ) ⊗ₖ (C.U f : Matrix e e ℂ))).trace = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      B.orth, C.orth]
    by_cases h : a = c <;> by_cases h' : b = f <;> simp [h, h']

def conjugate (B : ErrorBasis d G) : ErrorBasis d G where
  U a := BellOutput.conjugateUnitary (B.U a)
  index := B.index
  orth := by
    intro a b
    have h := congrArg (starRingEnd ℂ) (B.orth a b)
    simpa [BellOutput.conjugateUnitary, Matrix.trace, Matrix.mul_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, map_sum, apply_ite, mul_comm] using h

end ErrorBasis

variable {o k : Type*} [Fintype o] [DecidableEq o] [Nonempty o] [Fintype k]

/-- Kraus phases disappear on density matrices. Recording the stronger
Kraus-level relation makes covariance of tensor-product channels immediate. -/
def Covariant (T : KrausChannel d o k) (B : ErrorBasis d G) (V : G → unitary (Matrix o o ℂ)) :=
  ∀ a i, ∃ c : ℂ, Complex.normSq c = 1 ∧
    T.kraus i * (B.U a : Matrix d d ℂ) = c • ((V a : Matrix o o ℂ) * T.kraus i)

omit [Nonempty d] [Fintype G] [Nonempty G] [Nonempty o] in
theorem Covariant.output {T : KrausChannel d o k} {B : ErrorBasis d G} {V}
    (cov : Covariant T B V) (ρ : DensityMatrix d) (a : G) :
    T.output (ρ.unitaryConjugate (B.U a)) = (T.output ρ).unitaryConjugate (V a) := by
  apply DensityMatrix.ext
  change (∑ i, T.kraus i * ((B.U a : Matrix d d ℂ) * ρ.matrix * (B.U a : Matrix d d ℂ)ᴴ) *
      (T.kraus i)ᴴ) =
    (V a : Matrix o o ℂ) * (∑ i, T.kraus i * ρ.matrix * (T.kraus i)ᴴ) * (V a : Matrix o o ℂ)ᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨c, hc, eq⟩ := cov a i
  have step : T.kraus i * ((B.U a : Matrix d d ℂ) * ρ.matrix * (B.U a : Matrix d d ℂ)ᴴ) *
        (T.kraus i)ᴴ =
      (T.kraus i * (B.U a : Matrix d d ℂ)) * ρ.matrix * (T.kraus i * (B.U a : Matrix d d ℂ))ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [step, eq]
  have cancel : star c * c = 1 := by rw [mul_comm, Complex.star_def, Complex.mul_conj, hc]; norm_num
  simp only [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul, cancel,
    one_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Even for nonuniform classical output flags, the twirled input maximizes
output entropy and each output orbit realizes its entropy deficit. -/
theorem Covariant.holevo_add_minimum {T : KrausChannel d o k} {B : ErrorBasis d G} {V}
    (cov : Covariant T B V) :
    T.holevo + T.minimumEntropy = (T.output (maximallyMixed d)).vonNeumann := by
  let w (_ : G) := 1 / (Fintype.card G : ℝ)
  have wpos : ∀ a, 0 ≤ w a := fun _ => by dsimp [w]; positivity
  have wsum : ∑ a, w a = 1 := by simp [w, Fintype.card_ne_zero]
  let S := (T.output (maximallyMixed d)).vonNeumann
  have orbit (ρ : DensityMatrix d) :
      (T.output ρ).vonNeumann ≤ S ∧ S - (T.output ρ).vonNeumann ≤ T.holevo := by
    let s a := T.output (ρ.unitaryConjugate (B.U a))
    have inRange a : s a ∈ T.outputs := ⟨_, rfl⟩
    have mean : DensityMatrix.mixture w wpos wsum s = T.output (maximallyMixed d) := by
      rw [← B.orbit_average ρ]
      apply DensityMatrix.ext
      change (∑ a, (w a : ℂ) • T.linearMap _) = T.linearMap (∑ a, (w a : ℂ) • _)
      simp only [map_sum, map_smul]
    have entropy a : (s a).vonNeumann = (T.output ρ).vonNeumann := by
      rw [show s a = _ from cov.output ρ a, DensityMatrix.unitaryConjugate_entropy]
    have signalSum : ∑ a, w a * (s a).vonNeumann = (T.output ρ).vonNeumann := by
      simp_rw [entropy]
      rw [← Finset.sum_mul, wsum, one_mul]
    have upper := EntropyMixtures.densityMatrix_mixture_entropy_concave w wpos wsum s
    rw [signalSum, mean] at upper
    refine ⟨upper, ?_⟩
    let E := Ensemble.ofFinite w wpos wsum s inRange
    have info := Ensemble.ofFinite_information w wpos wsum s inRange
    rw [signalSum, mean] at info
    exact info.symm.le.trans (le_csSup (information_bddAbove T.outputs) ⟨E, rfl⟩)
  have upper := FlagEntropy.range_holevo T T.minimumEntropy S (fun ρ =>
    ⟨minimumEntropy_le (show T.output ρ ∈ T.outputs from ⟨ρ, rfl⟩), (orbit ρ).1⟩)
  have lower : S - T.holevo ≤ T.minimumEntropy := by
    apply le_csInf (T.outputs_nonempty.image _)
    rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    linarith only [(orbit ρ).2]
  change _ = S
  linarith

end Nonadditivity.NonadditiveEntropy
