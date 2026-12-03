import CapacityGap.SMPhysicalRowsSequence
import CapacityGap.SMRecordLower
import CapacityGap.SMReportedBits

/-! The numerical contradiction of the supplemental row-query argument on the
Fourier records of the putatively saturating sequence of physical inputs. -/
noncomputable section
namespace Nonadditivity.SMPhysicalRows
open Filter Topology LocalChart QualitativeParameters

variable {p : ℕ} [Fact p.Prime]

/-- Both sides of the numerical contradiction concern the information of the very
same Fourier ensemble. Every input may use its own number of channel copies. -/
theorem near_information_bits (Q : Bounds p) (big : 10^8 ≤ Q.L) (words : ℕ)
    (m : ℕ → ℕ) (F : ∀ i, RecoveryFrame p (m i)) (hm : ∀ i, 0 < m i)
    (sizes : Tendsto m atTop atTop) (est : ∀ i, NonadditiveFrameShortfall.Estimates (F i) Q words)
    (lists : ∀ i, NonadditiveList.OnForm (F i).J words)
    (T : ∀ i, (F i).Trial) (δ : ℕ → ℝ) (positive : ∀ i, 0 ≤ δ i)
    (zero : Tendsto δ atTop (𝓝 0))
    (near : ∀ i, ((((T i).copies+1)*m i : ℕ):ℝ)*
      (Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ i) ≤ (F i).meanDeficit (T i).copies (T i).state Q.l) :
    ∃ R : ∀ i, Assignment (F i) ((T i).copies+1), (∀ i, (R i).Packed Q.root) ∧
      (∀ a > Real.logb 2 2.03, ∀ᶠ i in atTop, (R i).infoRate Q.l (15/Q.L) / Real.log 2 ≤ a) ∧
      (∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ (R i).infoRate Q.l (15/Q.L) / Real.log 2) := by
  let t := 15/Q.L
  let n := fun i => (T i).copies+1
  obtain ⟨R, packed, word, upper, error⟩ :=
    near_records Q big words m F hm sizes est T δ positive zero near
  obtain ⟨overhead, vanishes, rows⟩ := record_lower_cofinal Q big words m F n
    (fun _ => Nat.succ_pos _) hm sizes est lists R packed
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨R, packed, fun a ha => (upper _ ((div_lt_iff₀ pos).mp ha)).mono
    (fun _ h => (div_le_iff₀ pos).mpr h), ?_⟩
  refine SMRows.numericalLowerBound_bits Q.L Q.l Q.theta big Q.retention_hi Q.rate
    (fun i => (R i).wordRate Q.l t / Real.log 2) (fun i => (R i).errorRate Q.l t)
    _ (fun i => overhead i / Real.log 2) ?_ error
    (by simpa using vanishes.div_const (Real.log 2)) ?_
  · intro a ha
    exact (word _ ((lt_div_iff₀ pos).mp ha)).mono fun _ h => (le_div_iff₀ pos).mpr h
  · filter_upwards [rows] with i h
    have scaled := div_le_div_of_nonneg_right h pos.le
    convert scaled using 1
    dsimp only [t]
    ring

/-- The same two estimates in the model's native entropy unit. -/
theorem near_information (Q : Bounds p) (big : 10^8 ≤ Q.L) (words : ℕ)
    (m : ℕ → ℕ) (F : ∀ i, RecoveryFrame p (m i)) (hm : ∀ i, 0 < m i)
    (sizes : Tendsto m atTop atTop) (est : ∀ i, NonadditiveFrameShortfall.Estimates (F i) Q words)
    (lists : ∀ i, NonadditiveList.OnForm (F i).J words)
    (T : ∀ i, (F i).Trial) (δ : ℕ → ℝ) (positive : ∀ i, 0 ≤ δ i)
    (zero : Tendsto δ atTop (𝓝 0))
    (near : ∀ i, ((((T i).copies+1)*m i : ℕ):ℝ)*
      (Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ i) ≤ (F i).meanDeficit (T i).copies (T i).state Q.l) :
    ∃ R : ∀ i, Assignment (F i) ((T i).copies+1), (∀ i, (R i).Packed Q.root) ∧
      (∀ a > (1 : ℝ), ∀ᶠ i in atTop, (R i).infoRate Q.l (15/Q.L) ≤ a) ∧
      (∀ a < (1.175838 : ℝ), ∀ᶠ i in atTop, a ≤ (R i).infoRate Q.l (15/Q.L)) := by
  obtain ⟨R, packed, upper, lower⟩ :=
    near_information_bits Q big words m F hm sizes est lists T δ positive zero near
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨R, packed, ?_, ?_⟩
  · intro a ha
    have threshold : Real.log 2.03 ≤ 1 := by
      rw [show (2.03:ℝ) = 2*1.015 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.015)]
    exact (upper _ ((div_lt_div_iff_of_pos_right pos).mpr (threshold.trans_lt ha))).mono fun _ h =>
      (div_le_div_iff_of_pos_right pos).mp h
  · intro a ha
    exact (lower _ ((div_lt_div_iff_of_pos_right pos).mpr ha)).mono fun _ h =>
      (div_le_div_iff_of_pos_right pos).mp h

/-- A cofinal sequence of near-saturating inputs is ruled out by the independent
row-query bound on the Fourier ensembles. -/
theorem no_near_sequence (Q : Bounds p) (big : 10^8 ≤ Q.L) (words : ℕ)
    (m : ℕ → ℕ) (F : ∀ i, RecoveryFrame p (m i)) (hm : ∀ i, 0 < m i)
    (sizes : Tendsto m atTop atTop) (est : ∀ i, NonadditiveFrameShortfall.Estimates (F i) Q words)
    (lists : ∀ i, NonadditiveList.OnForm (F i).J words)
    (T : ∀ i, (F i).Trial) (δ : ℕ → ℝ) (positive : ∀ i, 0 ≤ δ i)
    (zero : Tendsto δ atTop (𝓝 0))
    (near : ∀ i, ((((T i).copies+1)*m i : ℕ):ℝ)*
      (Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ i) ≤ (F i).meanDeficit (T i).copies (T i).state Q.l) :
    False := by
  obtain ⟨R, _, upper, lower⟩ :=
    near_information_bits Q big words m F hm sizes est lists T δ positive zero near
  let information i := (R i).infoRate Q.l (15/Q.L) / Real.log 2
  obtain ⟨hi, lo⟩ := SMRows.equationNine_current information upper lower
  have above : atTop.IsBoundedUnder (· ≤ ·) information :=
    ⟨_, upper _ (lt_add_one _)⟩
  have below : atTop.IsBoundedUnder (· ≥ ·) information :=
    ⟨_, lower _ (sub_one_lt _)⟩
  linarith only [lo, liminf_le_limsup above below, hi]

end Nonadditivity.SMPhysicalRows
