import CapacityGap.NonadditiveClaim
import CapacityGap.FixedShortfall
import CapacityGap.ActualPair
import CapacityGap.DilationPowers
import CapacityGap.DilationBell

/-! The fixed mask–dilation pair of the Letter. Rates and margins in the
public conclusion are in bits. The prime and margin precede the choice of
size, and both channels precede the separate blocklengths. -/

noncomputable section
namespace Nonadditivity
open ActualConsequences Channels RegularizedHolevo LocalChart QualitativeParameters
open Filter Topology
open scoped Matrix

namespace Dilation

/-- Joint input and output dimensions, counting all reported flags. -/
theorem register_dimensions (p m : ℕ) [Fact p.Prime] (hm : Even m) :
    let d := Fin (p^(m/2))
    Fintype.card (d × d) = p^m ∧
      Fintype.card (((Fin m → Bool) × d) × ((Fin m → (ZMod p)ˣ) × d)) =
        (2*p*(p-1))^m := by
  obtain ⟨k, hk⟩ := hm
  have half : m/2 + m/2 = m := by omega
  have quantum : p^(m/2) * p^(m/2) = p^m := by rw [← pow_add, half]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool, ZMod.card_units]
  refine ⟨quantum, ?_⟩
  rw [mul_pow, mul_pow, ← quantum]
  ac_rfl

/-- A uniform bound in nats passes to the model's regularized capacity in bits. -/
theorem cap_of_block_bounds (T : FiniteQuantumChannel) (B : ℝ)
    (blocks : ∀ n, normalizedPowerHolevo T.channel n * Real.log 2 ≤ B) :
    T.regularizedHolevo * Real.log 2 ≤ B := by
  apply (le_div_iff₀ Scalar.log_two_pos).mp
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n, rfl⟩
  exact (le_div_iff₀ Scalar.log_two_pos).mpr (blocks n)

/-- On one specified chart, the entropy shortfall for the first channel
and the Fourier estimate for the second give a margin below the Bell
readout rate, before passing to the joint Holevo optimum. -/
theorem chart_rates {p g : ℕ} [Fact p.Prime] (A : Chart p g) (params : Bounds p)
    (ε : ℝ) (small : UniformRadial.slack p g ≤ ε/2)
    (short : A.shortfall params.l
      (params.l*params.theta - Real.log (1+params.k*params.u^2)/2) ε) :
    let m : ℕ := 2*g^2
    let h := Nat.sqrt p
    let hh := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
    let lo : 0 ≤ params.l := by linarith only [params.retention_lo]
    let hi : params.l ≤ 1 := by linarith only [params.retention_hi]
    let U := ChartPresentation.unitaries A
    let T := FiniteQuantumChannel.ofKraus (Flagged.maskChannel params.l lo hi U)
    let S := FiniteQuantumChannel.ofKraus (partner hh U)
    let rate := (m : ℝ)*params.l*Real.log ((p : ℝ)/h)/Real.log 2
    T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*(ε/(2*Real.log 2)) ≤ rate ∧
      rate ≤ (T.channel.tensor S.channel).holevoBits := by
  let m : ℕ := 2*g^2
  let h := Nat.sqrt p
  have hh : 0 < h := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have hhp : h ≤ p := Nat.sqrt_le_self p
  have lo : 0 ≤ params.l := by linarith only [params.retention_lo]
  have hi : params.l ≤ 1 := by linarith only [params.retention_hi]
  let U := ChartPresentation.unitaries A
  let T := FiniteQuantumChannel.ofKraus (Flagged.maskChannel params.l lo hi U)
  let S := FiniteQuantumChannel.ofKraus (partner hh U)
  let V := Real.log (1 + params.k*params.u^2)/2
  let B := params.l*params.theta - V
  have mask := cap_of_block_bounds T ((m : ℝ)*(B-ε)) (fun n =>
    ActualPair.normalized _ n m _ (MaskCapacity.all_rates A params.l B ε lo hi short n))
  have dil := cap_of_block_bounds S ((m : ℝ)*(V+UniformRadial.slack p g)) (fun n =>
    ActualPair.normalized _ n m _ (by
      simpa only [V, params.k_eq] using chart_all_powers A hh hhp n params.u
        (by simpa only [params.root_eq] using params.u_eq) params.u_pos.le params.u_lt_one.le))
  constructor
  · change T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*(ε/(2*Real.log 2)) ≤
      (m : ℝ)*params.l*Real.log ((p : ℝ)/h)/Real.log 2
    apply (le_div_iff₀ Scalar.log_two_pos).mpr
    have convert : ε/(2*Real.log 2)*Real.log 2 = ε/2 := by
      field_simp [Scalar.log_two_pos.ne']
    rw [add_mul, add_mul, mul_assoc (m : ℝ), convert]
    have offset := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
    dsimp only [B] at mask
    rw [params.theta_eq, params.root_eq] at mask
    nlinarith only [mask, dil, offset]
  · exact div_le_div_of_nonneg_right (bell_chart A hh hhp params.l lo hi) Scalar.log_two_pos.le

end Dilation

/-- The Bell rate beats both separate regularized capacities by a positive
number of bits per coordinate for the mask and dilation channels. -/
theorem nonadditiveDilationSeparation : Dilation.FixedPairSeparation := by
  intro p inst big
  let params := Classical.choice (QualitativeParameters.bounds p big)
  obtain ⟨A, ε, pos, short⟩ := FixedShortfall.charts p big params
  have small := ((UniformRadial.slack_tendsto p).comp
    (tendsto_add_atTop_nat 1)).eventually_lt_const (half_pos pos)
  obtain ⟨g₀, tail⟩ := eventually_atTop.mp (short.and small)
  refine ⟨ε/(2*Real.log 2), div_pos pos (mul_pos (by norm_num) Scalar.log_two_pos), g₀, ?_⟩
  intro g hg
  let m : ℕ := 2*(g+1)^2
  let h := Nat.sqrt p
  let U := ChartPresentation.unitaries (A g)
  have hh : 0 < h := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have lo : 0 ≤ params.l := by linarith only [params.retention_lo]
  have hi : params.l ≤ 1 := by linarith only [params.retention_hi]
  let P := Flagged.maskChannel params.l lo hi U
  let Q := Dilation.partner hh U
  let T := FiniteQuantumChannel.ofKraus P
  let S := FiniteQuantumChannel.ofKraus Q
  obtain ⟨identity, trace, mul⟩ := ChartPresentation.projective (A g)
  obtain ⟨sat, slack⟩ := tail g hg
  obtain ⟨cap, bell⟩ := Dilation.chart_rates (A g) params ε slack.le sat
  have ret : params.l = ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h) := by
    rw [params.l_eq, params.root_eq]
  let rate := (m : ℝ)*params.l*Real.log ((p : ℝ)/h)/Real.log 2
  have cap' : T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*(ε/(2*Real.log 2)) ≤ rate := cap
  have bell' : rate ≤ (FiniteQuantumChannel.ofKraus (P.tensor Q)).chi := bell
  have rate_eq := congrArg (fun l : ℝ => (m : ℝ)*l*Real.log ((p : ℝ)/h)/Real.log 2) ret
  refine ⟨U, identity, trace, mul, P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k b i j
    simp only [P, Flagged.maskChannel, Flagged.independentChannel,
      TensorFlags.flagged_kraus, ret]
    rfl
  · intro k a i j
    simp only [Q, Dilation.partner, SubsetCapacity.pairChannel,
      TensorFlags.flagged_kraus, SubsetCapacity.prob]
    rfl
  · exact (Dilation.register_dimensions p m (even_two_mul _)).1
  · exact (Dilation.register_dimensions p m (even_two_mul _)).2
  · exact cap'.trans_eq rate_eq
  · intro r s
    exact (add_le_add (add_le_add (T.normalizedPowerHolevo_le_regularized r)
      (S.normalizedPowerHolevo_le_regularized s)) le_rfl).trans (cap'.trans_eq rate_eq)
  · exact rate_eq.symm.le.trans bell'

end Nonadditivity
