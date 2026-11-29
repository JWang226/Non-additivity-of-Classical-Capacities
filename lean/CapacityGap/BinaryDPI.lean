import CapacityGap.Affinity
import CapacityGap.FlagEntropy
import QIT.Information.Entropy.MutualInformationDPI

/-! Binary testing of a finite pair in nats, including singular references. -/
noncomputable section
namespace Nonadditivity.BinaryDPI
open Entropy QIT
open scoped Matrix MatrixOrder ComplexOrder
open Affinity (Mat)
variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev state (a : DensityMatrix d) := FlagEntropy.toState a

private theorem supports (a b : QIT.State d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    Matrix.Supports a.matrix b.matrix := by
  have H := Matrix.Supports.left_of_posSemidef_add a.pos (Matrix.le_iff.mp hd)
  rw [add_sub_cancel] at H
  intro v hv
  exact H v (by rw [Matrix.smul_mulVec, hv, smul_zero])

private theorem finite_formula (a b : QIT.State d) (h : Matrix.Supports a.matrix b.matrix) :
    a.relativeEntropy b = ((-a.vonNeumann -
      (a.matrix*cfc Real.log b.matrix).trace.re / Real.log 2 : ℝ) : EReal) := by
  rw [QIT.State.relativeEntropy_eq_coe_of_supports _ _ h]
  congr 1
  have he := QIT.State.vonNeumann_psdSupportCompressedState_eq a b.pos h
  have ht := QIT.State.trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero a b.pos h
  have hf : (fun x : ℝ => if x = 0 then 0 else Real.log x) = Real.log := by
    funext x; split <;> simp_all
  rw [hf] at ht
  simp only [QIT.State.relativeEntropyPSDReferenceTraceLogFinite, he]
  change -a.vonNeumann - (psdSupportCompress b.matrix b.pos a.matrix * _).trace.re / Real.log 2 = _
  rw [ht]

theorem actual_relativeEntropy (a b : DensityMatrix d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    (state a).relativeEntropy (state b) = ((Affinity.relativeEntropy a b / Real.log 2 : ℝ) : EReal) := by
  rw [finite_formula _ _ (supports (state a) (state b) hd)]
  congr 1
  have hlog : cfc Real.log b.matrix = Affinity.logState b := b.positive.isHermitian.cfc_eq _
  have he := FlagEntropy.toState_entropy a
  have hn : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Affinity.relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Affinity.same_log]
  change -(state a).vonNeumann - (a.matrix * cfc Real.log b.matrix).trace.re / Real.log 2 = _
  rw [hlog, sub_div]
  have he' : -(state a).vonNeumann = (∑ i, a.weights i * Real.log (a.weights i))/Real.log 2 := by
    apply (eq_div_iff hn.ne').2
    change (state a).vonNeumann * Real.log 2 = -(∑ i, a.weights i * Real.log (a.weights i)) at he
    linarith only [he]
  rw [he']

/-- Quantum DPI to the two outcomes of the supplied effect.  The false
acceptance bound and the true acceptance probability refer to its Born
probabilities, and the logarithms are natural. -/
theorem binary_test (a b : DensityMatrix d) {K B : ℝ} (hd : a.matrix ≤ K • b.matrix)
    (P : Mat d) (hP : 0 ≤ P) (hP1 : P ≤ 1) (hq : (b.matrix*P).trace.re ≤ B) :
    -(a.matrix*P).trace.re * Real.log B - Real.log 2 ≤ Affinity.relativeEntropy a b := by
  let M := QIT.POVM.binaryOfEffect P (Matrix.nonneg_iff_posSemidef.mp hP) hP1
  let Φ := QIT.Channel.measure M
  let A := Φ.applyState (state a)
  let R := Φ.applyState (state b)
  let t (c : DensityMatrix d) (u : Bool) := (c.matrix*M.effects u).trace.re
  have hpos (c : DensityMatrix d) (u : Bool) : 0 ≤ t c u := (RCLike.nonneg_iff.mp
    (AdjointPurity.trace_mul_nonneg c.positive (M.pos u))).1
  have dist (c : DensityMatrix d) : (Φ.applyState (state c)).matrix =
      Matrix.diagonal (fun u => (t c u : ℂ)) := by
    change (QIT.Channel.measure M).map (state c).matrix = _
    rw [QIT.Channel.measure_map_state_diagonal M (state c)]
    congr 1
    funext u
    apply Complex.ext
    · rfl
    · exact (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg c.positive (M.pos u))).2
  have hf (c : DensityMatrix d) : t c false = 1-t c true := by
    change (c.matrix*(1-P)).trace.re = 1 - (c.matrix*P).trace.re
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, c.normalized, Complex.sub_re]
    rfl
  have hm : A.matrix ≤ K • R.matrix := by
    have h := Φ.mapsPositive _ (Matrix.le_iff.mp hd)
    rw [map_sub, Φ.map.map_smul_of_tower] at h
    exact h
  have hdata := QIT.State.relativeEntropy_dataProcessing_channel_ge (state a) (state b) Φ
  rw [actual_relativeEntropy a b hd] at hdata
  change A.relativeEntropy R ≤ _ at hdata
  rw [finite_formula A R (supports A R hm), EReal.coe_le_coe_iff] at hdata
  have tr : (A.matrix*cfc Real.log R.matrix).trace.re =
      t a false * Real.log (t b false) + t a true * Real.log (t b true) := by
    rw [show A.matrix = _ from dist a, show R.matrix = _ from dist b,
      QIT.cfc_diagonal_ofReal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_bool]
    simp [← Complex.ofReal_mul, add_comm]
  rw [tr] at hdata
  have hlog := Real.log_pos one_lt_two
  have hs : A.vonNeumann ≤ 1 := by
    simpa [QIT.log2, hlog.ne'] using A.vonNeumann_le_log_card
  have hfalse : t a false * Real.log (t b false) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (hpos a false) (Real.log_nonpos (hpos b false) (by rw [hf]; linarith only [hpos b true]))
  have htrue : t a true * Real.log (t b true) ≤ t a true * Real.log B := by
    by_cases hz : t b true = 0
    · have hle := Affinity.trace_mono P (Matrix.nonneg_iff_posSemidef.mp hP) hd
      rw [Matrix.trace_mul_comm P a.matrix, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_mul_comm P b.matrix] at hle
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
      change t a true ≤ K*t b true at hle
      have ht : t a true = 0 := by rw [hz, mul_zero] at hle; exact le_antisymm hle (hpos a true)
      simp [ht]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log ((hpos b true).lt_of_ne (Ne.symm hz)) hq) (hpos a true)
  have H := (le_div_iff₀ hlog).mp hdata
  rw [sub_mul, div_mul_cancel₀ _ hlog.ne'] at H
  change -(t a true) * Real.log B - Real.log 2 ≤ _
  linarith only [H, hfalse, htrue, mul_le_mul_of_nonneg_right hs hlog.le]

end Nonadditivity.BinaryDPI
