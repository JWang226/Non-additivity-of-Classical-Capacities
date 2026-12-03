import CapacityGap.SMPhysicalRowsTrial
import CapacityGap.SMPhysicalRowsLimits
import CapacityGap.SMPhysicalRowsTests
import CapacityGap.NonadditiveFrameShortfall

/-! Physical records along any cofinal sequence of putatively saturating inputs,
with no restriction on the tensor power chosen at each dimension. -/
noncomputable section
namespace Nonadditivity.SMPhysicalRows
open Filter Topology LocalChart QualitativeParameters

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1200000 in
theorem near_records (Q : Bounds p) (big : 10^8 ≤ Q.L) (words : ℕ)
    (m : ℕ → ℕ) (F : ∀ i, RecoveryFrame p (m i)) (hm : ∀ i, 0 < m i)
    (sizes : Tendsto m atTop atTop) (est : ∀ i, NonadditiveFrameShortfall.Estimates (F i) Q words)
    (T : ∀ i, (F i).Trial) (δ : ℕ → ℝ) (positive : ∀ i, 0 ≤ δ i)
    (zero : Tendsto δ atTop (𝓝 0))
    (near : ∀ i, ((((T i).copies+1)*m i : ℕ):ℝ)*
      (Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ i) ≤ (F i).meanDeficit (T i).copies (T i).state Q.l) :
    let t := 15 / Q.L
    ∃ R : ∀ i, Assignment (F i) ((T i).copies+1),
      (∀ i, (R i).Packed Q.root) ∧
      (∀ a < t*(1-Q.l)*Q.theta, ∀ᶠ i in atTop, a ≤ (R i).wordRate Q.l t) ∧
      (∀ a > Real.log 2.03, ∀ᶠ i in atTop, (R i).infoRate Q.l t ≤ a) ∧
      (∀ a > 1 - Real.exp (-(9*t)), ∀ᶠ i in atTop, (R i).errorRate Q.l t ≤ a) := by
  intro t
  let n := fun i => (T i).copies+1
  have hn (i) : 0<n i := Nat.succ_pos _
  let X := fun i => (T i).block (hm i)
  let η := fun i => (m i : ℝ)^(-(1/8 : ℝ))
  let r := fun i => 1/Real.sqrt (m i)
  let K := 1+Q.k*Q.u
  have sizesR := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp sizes
  have zeroη : Tendsto η atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp sizesR
  have zeror : Tendsto r atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp sizesR)
  have htotal : Tendsto (fun i => n i * m i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (hn i)) sizes
  have inv : Tendsto (fun i => ((X i).m:ℝ)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp htotal)
  have lo : 0<Q.l := by linarith only [Q.retention_lo]
  have hi : Q.l<1 := by linarith only [Q.retention_hi]
  have cost : Tendsto (fun i => (X i).completionRate Q.l) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => (X i).completion_nonneg _ lo.le hi.le) _ zeror
    intro i
    apply NonadditiveMeanCore.physical_rate ((F i).system (n i)) (Nat.mul_pos (hn i) (hm i))
      (T i).state (T i).full_rank (F i).C (F i).contains Q.l
    rw [NonadditiveMeanCore.block_mean (F i).C (F i).contains]
    exact mul_le_mul_of_nonneg_left (est i).cost (Nat.cast_nonneg _)
  have logK : Real.log K = Q.theta := by rw [Q.theta_eq]; exact congrArg Real.log Q.ratio
  have contact (i : ℕ) : (X i).saturated Q.k Q.u Q.l K (δ i) := by
    apply (T i).saturated_of_near
    rw [logK]
    exact near i
  obtain ⟨P,eff,reject⟩ := exact_tests X K Q.k Q.u Q.l δ η Q.kpos.le Q.u_pos Q.u_lt_one
    rfl Q.contact lo hi zero zeroη inv cost (fun i => (est i).moment _ (T i).state) contact
  let old := fun i => (1-t)*(X i).mean Q.l (fun a => 1-(((X i).extra a).matrix*P i a).trace.re)
  have zeroOld : Tendsto old atTop (𝓝 0) := by simpa only [mul_zero] using reject.const_mul (1-t)
  choose R packed physical using fun i => trial_record (F i) Q big (hm i) (T i) (δ i) (η i)
    (P i) (est i).cost ((est i).moment _ (T i).state) (eff i) (near i)
  let z := fun i => Real.sqrt (δ i+η i)
  have limits := secant_limits Q big δ η r old zero zeroη zeror zeroOld fun i =>
    add_pos_of_nonneg_of_pos (positive i) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hm i)) _)
  obtain ⟨width, word, memory, error⟩ := limits
  refine ⟨R, packed, ?_, ?_, ?_⟩
  · intro a ha
    filter_upwards [word a ha,width] with i hi hz
    exact hi.trans (physical i (z i) hz.1 hz.2).1
  · intro a ha
    filter_upwards [memory a ha,width] with i hi hz
    exact (physical i (z i) hz.1 hz.2).2.1.trans hi
  · intro a ha
    filter_upwards [error a ha,width] with i hi hz
    exact (physical i (z i) hz.1 hz.2).2.2.trans hi

end Nonadditivity.SMPhysicalRows
