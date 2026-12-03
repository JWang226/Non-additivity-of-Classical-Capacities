import CapacityGap.NonadditiveFrameTrial
import CapacityGap.NonadditiveSingleWeightTests
import CapacityGap.NonadditiveMeanCoreExceptional

/-! A dimension-independent strict entropy margin for each prescribed
recovery frame. The uniform quantifiers allow even adversarial choices
of the form, the tensor power, and the block input. -/

noncomputable section
namespace Nonadditivity.NonadditiveFrameShortfall
open Filter Topology LocalChart QualitativeParameters
open scoped Matrix MatrixOrder ComplexOrder

variable {p m : ℕ} [Fact p.Prime]

structure Estimates (F : RecoveryFrame p m) (q : Bounds p) (words : ℕ) : Prop where
  count : F.wordCount = words
  cost : MaskDerivative.mean (NonadditiveMeanCore.added F.C) q.l ≤ Real.sqrt m
  moment : ∀ n : ℕ, ∀ ρ : Entropy.DensityMatrix (Fin (n+1) → F.R),
    (∑ v, q.u^(Finset.univ.filter (fun i => v i≠0)).card *
      Complex.normSq (ρ.matrix * (F.system (n+1)).W v).trace) ≤
      Real.exp ((((n+1)*m : ℕ) : ℝ)*((m : ℝ)^(-(1/8 : ℝ))+Real.log (1+q.k*q.u^2)/2))

set_option maxHeartbeats 1800000 in
/-- One positive margin works at all sufficiently large dimensions, on
every frame satisfying these estimates with the same finite word bound. -/
theorem uniform (q : Bounds p) (big : 10^8 ≤ q.L) (words : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ F : RecoveryFrame p m, Estimates F q words →
      F.shortfall q.l (q.l*q.theta-Real.log (1+q.k*q.u^2)/2) τ := by
  classical
  let ceiling := q.l*q.theta-Real.log (1+q.k*q.u^2)/2
  let δ := fun i : ℕ => 1/((i:ℝ)+1)
  by_contra fail
  have chooseBad (i : ℕ) : ∃ m ≥ i+1, ∃ F : RecoveryFrame p m,
      Estimates F q words ∧ ¬F.shortfall q.l ceiling (δ i) := by
    by_contra! good
    exact fail ⟨δ i, by dsimp [δ]; positivity, eventually_atTop.2 ⟨i+1, good⟩⟩
  choose m grows F hF bad using chooseBad
  choose T near using fun i => (F i).witness q.l ceiling (δ i) (bad i)
  let n := fun i => (T i).copies+1
  have hm (i) : 0 < m i := (Nat.succ_pos i).trans_le (grows i)
  have hn (i) : 0 < n i := Nat.succ_pos _
  let X := fun i => (T i).block (hm i)
  let η := fun i => (m i : ℝ)^(-(1/8 : ℝ))
  let r := fun i => 1/Real.sqrt (m i)
  let K := 1+q.k*q.u
  let t := 15/q.L
  let atom := (Real.log 2/3)*(200*(words:ℝ))
  let extra := fun i => RegularMasks.joint q.l t (fun b c : Fin (n i*m i) → Bool =>
    ((SprinkledRecovery.regularBlocks (F i) b c)ᶜ.card:ℝ))/(n i:ℝ)
  have sizes : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (grows i)) tendsto_id
  have sizesR := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp sizes
  have zeroδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have zeroη : Tendsto η atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp sizesR
  have zeror : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp sizesR)
  have inv : Tendsto (fun i => ((X i).m:ℝ)⁻¹) atTop (𝓝 0) := by
    apply LocalTests.inv_size_zero X
    exact fun i => (grows i).trans (Nat.le_mul_of_pos_left _ (hn i))
  have lo : 0<q.l := by linarith only [q.retention_lo]
  have hi : q.l<1 := by linarith only [q.retention_hi]
  have cost : Tendsto (fun i => (X i).completionRate q.l) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => (X i).completion_nonneg _ lo.le hi.le) _ zeror
    intro i
    apply NonadditiveMeanCore.physical_rate ((F i).system (n i)) (Nat.mul_pos (hn i) (hm i))
      (T i).state (T i).full_rank (F i).C (F i).contains q.l
    rw [NonadditiveMeanCore.block_mean (F i).C (F i).contains]
    exact mul_le_mul_of_nonneg_left (hF i).cost (Nat.cast_nonneg _)
  have logK : Real.log K = q.theta := by rw [q.theta_eq]; exact congrArg Real.log q.ratio
  have contact (i : ℕ) : (X i).saturated q.k q.u q.l K (δ i) := by
    apply (T i).saturated_of_near
    rw [logK]
    exact (near i).le
  obtain ⟨ω,P,_,hω,pos,eff,reject⟩ := NonadditiveSingleWeight.local_tests X K q.k q.u q.l δ η
    q.kpos.le q.u_pos q.u_lt_one rfl q.contact lo hi zeroδ zeroη inv cost
    (fun i => (hF i).moment _ (T i).state) contact
  let old := fun i => (X i).mean q.l (fun a => 1-(((X i).extra a).matrix*P i a).trace.re)
  have books (i : ℕ) := NonadditiveFrameTrial.bound (F i) q big (hm i) (T i) (δ i) (η i)
    (ω i) (pos i).le (P i) (hF i).cost ((hF i).moment _ (T i).state)
    (fun a => ⟨(eff i a).1,(eff i a).2.1,
      (X i).fixed_of_commutes a (P i a) (eff i a).2.2.2,(eff i a).2.2.1⟩) (near i).le
  have zeroOld : Tendsto (fun i => (1-t)*old i) atTop (𝓝 0) := by
    simpa only [mul_zero] using reject.const_mul (1-t)
  have budget := ShortfallBudget.eventual q big δ η r ω _ zeroδ zeroη zeror hω zeroOld
  have zeroEx : Tendsto extra atTop (𝓝 0) := by
    dsimp only [extra,t]
    rw [q.L_eq]
    exact NonadditiveMeanCore.exceptional_cofinal m n sizes hn (fun i => (F i).C)
      (fun i => (F i).contains) q.l q.retention_lo q.retention_hi (q.L_eq ▸ big)
      (fun i => (hF i).cost)
  have waste : Tendsto (fun i => atom/(m i:ℝ)+extra i*(q.L/3)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat atom).comp sizes).add
      (zeroEx.mul_const (q.L/3))
  have lp : 0 < q.L := by linarith only [big]
  let a := (78:ℝ)/10/q.L
  have a0 : 0≤a := by dsimp [a]; positivity
  have a1 : a≤0.008 := (div_le_iff₀ lp).2 (by linarith)
  have small : (0:ℝ)<0.01 := by norm_num
  obtain ⟨i, ⟨word, memory, error⟩, width, overhead⟩ :=
    (budget.and ((hω.eventually_lt_const small).and (waste.eventually_lt_const small))).exists
  apply MemoryBudget.impossible memory word error a1 overhead.le width.le a0
  have book := books i
  dsimp only at book
  rw [(hF i).count] at book
  dsimp only [atom, extra, n, a, t, old, X, r]
  linarith only [book]

end Nonadditivity.NonadditiveFrameShortfall
