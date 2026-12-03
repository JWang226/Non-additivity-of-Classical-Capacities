import CapacityGap.NonadditiveMeasuredClaim
import CapacityGap.NonadditiveSeparation
import CapacityGap.NonadditiveReadout

/-! A single Bell measurement on one joint use already beats the separate
regularized capacities of the very same finite Kraus channels. -/

noncomputable section
namespace Nonadditivity

open Channels ActualConsequences Filter Topology
open scoped Matrix

/-- The normalized Bell vectors and the fixed measurement are specified
entry by entry in the statement. The measured information is in bits. -/
theorem nonadditiveMeasuredSeparation : Dilation.MeasuredSeparation := by
  obtain ⟨p, prime, big⟩ := QualitativeParameters.exists_prime
  letI : Fact p.Prime := ⟨prime⟩
  let params := Classical.choice (QualitativeParameters.bounds p big)
  obtain ⟨charts, ε, positive, short⟩ := FixedShortfall.charts p big params
  have small := ((UniformRadial.slack_tendsto p).comp
    (tendsto_add_atTop_nat 1)).eventually_lt_const (half_pos positive)
  obtain ⟨g, fit, slack⟩ := (short.and small).exists
  let A := charts g
  let m := 2*(g+1)^2
  let h := Nat.sqrt p
  let d := Fin (p^(m/2))
  let V := Fin m → ZMod p
  let flags := (Fin m → Bool) × (Fin m → (ZMod p)ˣ)
  let O := flags × V
  let U := ChartPresentation.unitaries A
  let W (a : V) := (U a : Matrix d d ℂ)
  have hh : 0 < h := Nat.sqrt_pos.mpr prime.pos
  have hhp : h ≤ p := Nat.sqrt_le_self _
  have lo : 0 ≤ params.l := by linarith only [params.retention_lo]
  have hi : params.l ≤ 1 := by linarith only [params.retention_hi]
  let P := Flagged.maskChannel params.l lo hi U
  let Q := Dilation.partner hh U
  let T := FiniteQuantumChannel.ofKraus P
  let S := FiniteQuantumChannel.ofKraus Q
  let rate := (m : ℝ)*params.l*Real.log ((p : ℝ)/h)/Real.log 2
  obtain ⟨cap, _⟩ := Dilation.chart_rates A params ε slack.le fit
  change T.regularizedHolevo+S.regularizedHolevo+(m : ℝ)*(ε/(2*Real.log 2)) ≤ rate at cap
  have gain : 0 < (m : ℝ)*(ε/(2*Real.log 2)) := by dsimp [m]; positivity
  have lower : T.regularizedHolevo + S.regularizedHolevo < rate := by linarith only [gain, cap]
  have ret : params.l = ((p : ℝ)-h)/((p : ℝ)+(h : ℝ)^2-2*h) := by
    rw [params.l_eq, params.root_eq]
  obtain ⟨identity, trace, mult⟩ := ChartPresentation.projective A
  obtain ⟨phase, mul, unit, adj, orth⟩ := BellChartLaws.laws A
  let e := BellChartLaws.index A
  let code := BellColumns.input W orth
  let D : unitary (Matrix O O ℂ) := BellDecode.basis W orth e
  let N := Dilation.readoutChannel params.l lo hi hh U e
  let law := fun a o => Dilation.basisProbability D (N.output (code a)) o
  have born : law = Dilation.readoutLaw hhp params.l := by
    funext a o
    exact Dilation.basisProbability_eq_of_diagonal D (N.output (code a))
      (Dilation.readoutLaw hhp params.l a)
      (Dilation.bell_output_law U W (fun _ => rfl) phase mul unit adj orth e hh hhp params.l lo hi a) o
  have info : Dilation.uniformInformationBits law = rate := by
    rw [born]
    exact Dilation.readoutLaw_information hh hhp params.l
  refine ⟨p, prime, big, g, U, identity, trace, mult, P, Q, ?_, ?_, e, code, ?_, D, ?_, ?_⟩
  · intro k b i j
    simp only [P, Flagged.maskChannel, Flagged.independentChannel, TensorFlags.flagged_kraus, ret]
    rfl
  · intro k a i j
    simp only [Q, Dilation.partner, SubsetCapacity.pairChannel, TensorFlags.flagged_kraus,
      SubsetCapacity.prob]
    rfl
  · intro a
    rfl
  · intro f f' y a
    change (1 : Matrix flags flags ℂ) f f' * BellColumns.amplitude W a (e.symm y) = _
    by_cases eq : f=f'
    · simp [eq, Matrix.one_apply, BellColumns.amplitude, Flagged.bellAmplitude, W]
    · simp [eq]
  · change Dilation.uniformInformationBits law = _ ∧ T.regularizedHolevo + S.regularizedHolevo <
      Dilation.uniformInformationBits law
    rw [info]
    exact ⟨congrArg (fun x : ℝ => (m : ℝ)*x*Real.log ((p : ℝ)/h)/Real.log 2) ret, lower⟩

end Nonadditivity
