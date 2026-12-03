import CapacityGap.NonadditiveScalingClaim
import CapacityGap.NonadditiveSeparation
import CapacityGap.NonadditiveEntropy
import CapacityGap.NonadditiveScalingDPI

/-! Extensive capacity, Holevo and minimum-output-entropy gaps on a single
family of actual mask and dilation channels, with both output records counted. -/

noncomputable section
namespace Nonadditivity
open ActualConsequences Channels LocalChart Filter Topology
open scoped Matrix

namespace NonadditiveScaling

private theorem log_dimension (q m : ℕ) :
    Scalar.log2 (q^m : ℕ) = (m : ℝ) * Scalar.log2 q := by
  unfold Scalar.log2
  rw [Nat.cast_pow, Real.log_pow]
  ring

end NonadditiveScaling

/-- The capacity, Holevo and minimum-output-entropy gaps scale with both
qubit counts for the same pair. -/
theorem nonadditiveExtensiveGaps : NonadditiveScaling.ExtensiveGaps := by
  intro p hp big
  let params := Classical.choice (QualitativeParameters.bounds p big)
  obtain ⟨A, ε, he, short⟩ := FixedShortfall.charts p big params
  have small := ((UniformRadial.slack_tendsto p).comp
    (tendsto_add_atTop_nat 1)).eventually_lt_const (half_pos he)
  obtain ⟨g₀, tail⟩ := eventually_atTop.mp (short.and small)
  let η := ε / (2 * Real.log 2)
  let q := 2*p*(p-1)
  let L := Scalar.log2 q
  have pTwo : 2 ≤ p := (Fact.out : p.Prime).two_le
  have large : p ≤ q := (show p ≤ 2*p by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have qlarge : 1 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Fact.out : p.Prime).one_lt large)
  have Lpos : 0 < L := div_pos (Real.log_pos qlarge) Scalar.log_two_pos
  have ηpos : 0 < η := div_pos he (mul_pos (by norm_num) Scalar.log_two_pos)
  have p_q : Scalar.log2 p ≤ L :=
    div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
      (Nat.cast_le.mpr large)) Scalar.log_two_pos.le
  let c := η/L
  have cpos : 0 < c := div_pos ηpos Lpos
  refine ⟨c, cpos, g₀, ?_⟩
  intro g hg
  let m := 2 * (g+1)^2
  let h := Nat.sqrt p
  let U := ChartPresentation.unitaries (A g)
  have hh : 0 < h := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have lo : 0 ≤ params.l := by linarith only [params.retention_lo]
  have hi : params.l ≤ 1 := by linarith only [params.retention_hi]
  let P := Flagged.maskChannel params.l lo hi U
  let Q := Dilation.partner hh U
  let T := FiniteQuantumChannel.ofKraus P
  let S := FiniteQuantumChannel.ofKraus Q
  let J := FiniteQuantumChannel.ofKraus (P.tensor Q)
  obtain ⟨identity, trace, mul⟩ := ChartPresentation.projective (A g)
  obtain ⟨sat, slack⟩ := tail g hg
  obtain ⟨cap, bell⟩ := Dilation.chart_rates (A g) params ε slack.le sat
  let rate := (m : ℝ) * params.l * Real.log ((p : ℝ) / h) / Real.log 2
  have cap' : T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*η ≤ rate := cap
  have bell' : rate ≤ J.chi := bell
  have ret : params.l = ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h) := by
    rw [params.l_eq, params.root_eq]
  obtain ⟨din, dout⟩ := Dilation.register_dimensions p m (even_two_mul _)
  have iSize : Scalar.log2 (Fintype.card J.Input) = (m : ℝ) * Scalar.log2 p := by
    rw [show Fintype.card J.Input = p^m from din, NonadditiveScaling.log_dimension]
  have oSize : Scalar.log2 (Fintype.card J.Output) = (m : ℝ) * L := by
    rw [show Fintype.card J.Output = q^m from dout, NonadditiveScaling.log_dimension]
  have ent : J.chi - T.chi - S.chi =
      (P.minimumEntropy + Q.minimumEntropy - (P.tensor Q).minimumEntropy) / Real.log 2 :=
    (NonadditiveEntropy.chart_gap_bits (A g) hh params.l lo hi).trans (by
      dsimp only [NonadditiveEntropy.minimumEntropyBits]; ring)
  have extensive (z : ℝ) (lower : (m : ℝ)*η ≤ z) (upper : z ≤ J.regularizedHolevo) :
      (c * Scalar.log2 (Fintype.card J.Input) ≤ z ∧ c * Scalar.log2 (Fintype.card J.Output) ≤ z) ∧
      (z ≤ Scalar.log2 (Fintype.card J.Input) ∧ z ≤ Scalar.log2 (Fintype.card J.Output)) := by
    have scale : c * ((m : ℝ)*L) = (m : ℝ)*η := by dsimp only [c]; field_simp [Lpos.ne']
    have both := upper.trans (NonadditiveScaling.regularized_le_input J)
    refine ⟨⟨?_, ?_⟩, both, upper.trans J.regularizedHolevo_le_log_output_dim⟩
    · rw [iSize]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p_q (Nat.cast_nonneg m))
        cpos.le).trans (scale.le.trans lower)
    · rw [oSize, scale]
      exact lower
  have capGap := extensive (J.regularizedHolevo - T.regularizedHolevo - S.regularizedHolevo)
    (by linarith only [cap', bell', J.chi_le_regularizedHolevo])
    (by linarith only [T.regularizedHolevo_nonneg, S.regularizedHolevo_nonneg])
  have holevoGap := extensive (J.chi - T.chi - S.chi)
    (by linarith only [cap', bell', T.chi_le_regularizedHolevo, S.chi_le_regularizedHolevo])
    (by linarith only [J.chi_le_regularizedHolevo, T.chi_nonneg, S.chi_nonneg])
  refine ⟨U, identity, trace, mul, P, Q, ?_, ?_, din, dout, ent, capGap, holevoGap, ent ▸ holevoGap⟩
  · intro k b i j
    simp only [P, Flagged.maskChannel, Flagged.independentChannel, TensorFlags.flagged_kraus, ret]
    rfl
  · intro k a i j
    simp only [Q, Dilation.partner, SubsetCapacity.pairChannel, TensorFlags.flagged_kraus,
      SubsetCapacity.prob]
    rfl

end Nonadditivity
