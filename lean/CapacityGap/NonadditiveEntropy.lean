import CapacityGap.NonadditiveEntropyOrbit
import CapacityGap.Dilation
import CapacityGap.BellChartLaws

/-! Equality of the one-use Holevo and minimum-output-entropy gaps for the
Nonadditive pair itself, including both of its classical output records. -/

noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Channels Entropy
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e o v G H F k s : Type*} [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype o] [DecidableEq o] [Fintype v] [DecidableEq v]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype F] [DecidableEq F] [Fintype k] [Fintype s]

/-- Each displacement commutes up to a phase with every other displacement. -/
def CommutesUpToPhase (B : ErrorBasis d G) :=
  ∀ x a, ∃ c : ℂ, Complex.normSq c = 1 ∧
    (B.U x : Matrix d d ℂ) * (B.U a : Matrix d d ℂ) =
      c • ((B.U a : Matrix d d ℂ) * (B.U x : Matrix d d ℂ))

omit [Fintype G] in
theorem CommutesUpToPhase.conjugate {B : ErrorBasis d G} (comm : CommutesUpToPhase B) :
    CommutesUpToPhase B.conjugate := by
  intro x a
  obtain ⟨c, hc, eq⟩ := comm x a
  refine ⟨conj c, (Complex.normSq_conj c).trans hc, ?_⟩
  ext i j : 1
  have h := congrArg (starRingEnd ℂ) (congrFun (congrFun eq i) j)
  simpa [ErrorBasis.conjugate, BellOutput.conjugateUnitary, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.map_apply, map_sum, smul_eq_mul] using h

/-- The output action fixes the public record and displaces the quantum output. -/
def flaggedAction (F : Type*) [Fintype F] [DecidableEq F] (B : ErrorBasis d G) (a : G) :=
  BellTensor.tensorUnitary (1 : unitary (Matrix F F ℂ)) (B.U a)

private theorem selector_displacement (f : F) (U : unitary (Matrix d d ℂ)) :
    (selector (ι := d) f)ᴴ * (U : Matrix d d ℂ) =
      ((1 : Matrix F F ℂ) ⊗ₖ (U : Matrix d d ℂ)) * (selector (ι := d) f)ᴴ := by
  ext ⟨z,i⟩ j : 1
  by_cases hz : z = f
  · subst z
    simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  · simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      hz]

omit [Fintype G] in
theorem flagged_covariant (B : ErrorBasis d G) (comm : CommutesUpToPhase B)
    (w : k → ℝ) (hw : ∀ i, 0 ≤ w i) (wsum : ∑ i, w i = 1) (noise : k → G) (flag : k → F) :
    Covariant (Flagged.channel w hw wsum (fun i => B.U (noise i)) flag) B (flaggedAction F B) := by
  intro a i
  obtain ⟨c, hc, eq⟩ := comm (noise i) a
  refine ⟨c, hc, ?_⟩
  let E := (selector (ι := d) (flag i))ᴴ
  let q : ℂ := Real.sqrt (w i)
  have kt : (Flagged.channel w hw wsum (fun i => B.U (noise i)) flag).kraus i =
      q • (E * (B.U (noise i) : Matrix d d ℂ)) := Matrix.mul_smul _ _ _
  have shift : E * (B.U a : Matrix d d ℂ) =
      (flaggedAction F B a : Matrix (F × d) (F × d) ℂ) * E := selector_displacement _ _
  rw [kt, Matrix.smul_mul, Matrix.mul_assoc, eq, Matrix.mul_smul, ← Matrix.mul_assoc, shift,
    Matrix.mul_assoc, Matrix.mul_smul, smul_comm]

omit [Fintype G] [Fintype H] in
theorem Covariant.tensor {T : KrausChannel d o k} {S : KrausChannel e v s}
    {B : ErrorBasis d G} {C : ErrorBasis e H} {V W}
    (covT : Covariant T B V) (covS : Covariant S C W) :
    Covariant (T.tensor S) (B.tensor C)
      (fun a => BellTensor.tensorUnitary (V a.1) (W a.2)) := by
  rintro ⟨a,b⟩ ⟨i,j⟩
  obtain ⟨c, hc, hx⟩ := covT a i
  obtain ⟨f, hf, hy⟩ := covS b j
  refine ⟨c * f, by simp [Complex.normSq_mul, hc, hf], ?_⟩
  change (T.kraus i ⊗ₖ S.kraus j) * ((B.U a : Matrix d d ℂ) ⊗ₖ (C.U b : Matrix e e ℂ)) =
    (c*f) • (((V a : Matrix o o ℂ) ⊗ₖ (W b : Matrix v v ℂ)) * (T.kraus i ⊗ₖ S.kraus j))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hx, hy, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]

private theorem mixed_tensor [Nonempty d] [Nonempty e] :
    (maximallyMixed d).tensor (maximallyMixed e) = maximallyMixed (d × e) := by
  apply DensityMatrix.ext
  simp [DensityMatrix.tensor, maximallyMixed, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul, Fintype.card_prod, div_eq_inv_mul, mul_comm]

/-- One-use minimum output von Neumann entropy in bits. -/
def minimumEntropyBits (T : KrausChannel d o k) : ℝ := T.minimumEntropy / Real.log 2

theorem minimumEntropy_gap [Nonempty d] [Nonempty e] [Nonempty G] [Nonempty H]
    [Nonempty o] [Nonempty v]
    {T : KrausChannel d o k} {S : KrausChannel e v s}
    {B : ErrorBasis d G} {C : ErrorBasis e H} {V W}
    (covT : Covariant T B V) (covS : Covariant S C W) :
    (T.tensor S).holevoBits - T.holevoBits - S.holevoBits =
      minimumEntropyBits T + minimumEntropyBits S - minimumEntropyBits (T.tensor S) := by
  have joint := (covT.tensor covS).holevo_add_minimum
  rw [← mixed_tensor, Channels.KrausChannel.tensor_output_entropy] at joint
  have gap : (T.tensor S).holevo - T.holevo - S.holevo =
      T.minimumEntropy + S.minimumEntropy - (T.tensor S).minimumEntropy := by
    linarith only [joint, covT.holevo_add_minimum, covS.holevo_add_minimum]
  simpa only [Channels.KrausChannel.holevoBits, minimumEntropyBits, sub_div, add_div] using
    congrArg (· / Real.log 2) gap

variable {p g h : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)

private def chartBasis : ErrorBasis (Fin (p^(2*g^2/2))) (Fin (2*g^2) → ZMod p) where
  U := ChartPresentation.unitaries A
  index := BellChartLaws.index A
  orth := by obtain ⟨_, _, _, _, orth⟩ := BellChartLaws.laws A; exact orth

private theorem chart_commutes : CommutesUpToPhase (chartBasis A) := by
  obtain ⟨phase, mul, unit, _, _⟩ := BellChartLaws.laws A
  intro x a
  refine ⟨phase x a * conj (phase a x), by simp [Complex.normSq_mul, unit], ?_⟩
  dsimp only [chartBasis]
  rw [mul x a, mul a x, add_comm a x, smul_smul]
  have cancel : conj (phase a x) * phase a x = 1 := by
    rw [mul_comm, Complex.mul_conj, unit]; norm_num
  rw [mul_assoc, cancel, mul_one]

/-- For the physical mask channel and its conjugated dilation partner on this
same chart, the one-use Holevo gain equals the minimum output entropy loss. -/
theorem chart_gap_bits (hh : 0 < h) (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    let P := Flagged.maskChannel l hl hl' (ChartPresentation.unitaries A)
    let Q := Dilation.partner hh (ChartPresentation.unitaries A)
    (P.tensor Q).holevoBits - P.holevoBits - Q.holevoBits =
      minimumEntropyBits P + minimumEntropyBits Q - minimumEntropyBits (P.tensor Q) := by
  let B := chartBasis A
  have mask : Covariant (Flagged.maskChannel l hl hl' (ChartPresentation.unitaries A)) B
      (flaggedAction (Fin (2*g^2) → Bool) B) := by
    apply flagged_covariant B (chart_commutes A)
  have dilation : Covariant (Dilation.partner hh (ChartPresentation.unitaries A)) B.conjugate
      (flaggedAction (Fin (2*g^2) → (ZMod p)ˣ) B.conjugate) := by
    apply flagged_covariant B.conjugate (chart_commutes A).conjugate
  exact minimumEntropy_gap mask dilation

end Nonadditivity.NonadditiveEntropy
