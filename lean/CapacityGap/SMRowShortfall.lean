import CapacityGap.NonadditiveFrameShortfall
import CapacityGap.NonadditiveAdmissibleBridge
import CapacityGap.NonadditiveAdmissibleProbability
import CapacityGap.NonadditiveFormTypical

/-! Extraction of one positive margin at each prime from the independent-row
contradiction. The dimension, blocklength, and density matrix in a hypothetical
near-saturating sequence may all vary. -/
noncomputable section
namespace Nonadditivity.SMRowShortfall
open Filter Topology LocalChart CoreTensor QualitativeParameters Dilation NonadditiveAdmissibility
open scoped Classical Matrix

/-- The physical limit argument rules out these cofinal sequences. The list
hypothesis here uses the manuscript's answer width and agreement threshold
on the same form as the physical trial. -/
def CofinalExclusion {p : ℕ} [Fact p.Prime] (q : Bounds p) (words : ℕ) : Prop :=
  ∀ (m : ℕ → ℕ) (F : ∀ i, RecoveryFrame p (m i)), (∀ i, 0 < m i) →
    Tendsto m atTop atTop →
    (∀ i, NonadditiveFrameShortfall.Estimates (F i) q words) →
    (∀ i, NonadditiveList.OnForm (F i).J words) →
    ∀ (T : ∀ i, (F i).Trial) (δ : ℕ → ℝ), (∀ i, 0 ≤ δ i) → Tendsto δ atTop (𝓝 0) →
    (∀ i, ((((T i).copies+1)*m i : ℕ):ℝ) * (maskCeiling q - δ i) ≤
      (F i).meanDeficit (T i).copies (T i).state q.l) → False

/-- If no one margin worked, failure at margin 1/(i+1) would supply a
violating input in some dimension at least i+1. The cofinal exclusion applies
to precisely these trials, including independently chosen blocklengths. -/
theorem uniform_frames {p words : ℕ} [Fact p.Prime] (q : Bounds p)
    (exclude : CofinalExclusion q words) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ F : RecoveryFrame p m,
      NonadditiveFrameShortfall.Estimates F q words → NonadditiveList.OnForm F.J words →
      F.shortfall q.l (maskCeiling q) τ := by
  classical
  let δ (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  by_contra fail
  have chooseBad (i : ℕ) : ∃ m ≥ i+1, ∃ F : RecoveryFrame p m,
      NonadditiveFrameShortfall.Estimates F q words ∧ NonadditiveList.OnForm F.J words ∧
        ¬F.shortfall q.l (maskCeiling q) (δ i) := by
    by_contra! good
    exact fail ⟨δ i, by dsimp [δ]; positivity, eventually_atTop.2 ⟨i+1, good⟩⟩
  choose m grows F estimates lists bad using chooseBad
  choose T near using fun i => (F i).witness q.l (maskCeiling q) (δ i) (bad i)
  have positive (i) := (Nat.succ_pos i).trans_le (grows i)
  have cofinal : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (grows i)) tendsto_id
  exact exclude m F positive cofinal estimates lists T δ (fun _ => by dsimp [δ]; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (near i).le)

/-- The matrix J determines both the physical frame and its exact residual
list family. Consequently the same entropy bound holds for every state at
every blocklength of this one channel. -/
theorem uniform_mask {p words : ℕ} [Fact p.Prime] (q : Bounds p)
    (positive : 0 < words) (exclude : CofinalExclusion q words) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ (hm : Even m) (J : Forms p m)
      (two : (2 : ZMod p) ≠ 0) (hn : (ChartCore.matrix J).toBilin'.Nondegenerate)
      (X : Representation (ChartCore.matrix J).toBilin' (Fin (p^(m/2)))),
      SingleMoment _ X q.u (dilationCeiling q + (m:ℝ)^(-(1/8:ℝ))) →
      NonadditiveMeanRadicalProbability.meanRadical J q.l ≤ Real.sqrt m → NonadditiveList.OnForm J words →
      MaskShortfall J two hn X hm q.l (maskCeiling q) τ := by
  obtain ⟨τ,pos,tail⟩ := uniform_frames q exclude
  refine ⟨τ,pos,?_⟩
  filter_upwards [tail] with m each
  intro hm J two hn X moment radical lists
  let B := (ChartCore.matrix J).toBilin'
  have ha : B.IsAlt := ChartCore.matrix_isAlt J two
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  obtain ⟨C,inc,reg,bound⟩ := NonadditiveMeanCore.complete_of_mean B ha.isRefl hn.1 hl radical
  let F : RecoveryFrame p m := {
    J := J, R := Fin (p^(m/2)), two_ne_zero := two, regular_form := hn,
    physical := X, cardinality := word_card p m hm,
    C := C, contains := inc, core_regular := reg,
    wordCount := words, wordCount_pos := positive, lists := NonadditiveList.frame_lists lists }
  have estimates : NonadditiveFrameShortfall.Estimates F q words := by
    refine ⟨rfl, ?_, ?_⟩
    · have one := bound 1
      rw [NonadditiveMeanCore.block_mean C inc] at one
      simpa only [Nat.cast_one, one_mul] using one
    · intro n ρ
      simpa only [add_comm ((m:ℝ)^(-(1/8:ℝ))) (Real.log (1+q.k*q.u^2)/2)] using moment n ρ
  exact each F estimates lists

/-- Combine the mask shortfall with the separate dilation bound and the joint
Bell rate. The resulting pair is fixed before taking the two independent
suprema over blocklengths. -/
theorem form_rates {p words : ℕ} [Fact p.Prime] (q : Bounds p) (big : 10^8 ≤ q.L)
    (positive : 0 < words) (exclude : CofinalExclusion q words) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, Even m → ∀ J : Forms p m,
      Admissible J words → FormRates p m τ J := by
  have two := NonadditiveForm.two_ne_zero (p := p) (by rw [←q.L_eq]; linarith only [big])
  obtain ⟨τ,pos,tail⟩ := uniform_mask q positive exclude
  have zero : Tendsto (fun m : ℕ => (m:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop
  refine ⟨τ,pos,?_⟩
  filter_upwards [tail, zero.eventually_lt_const (half_pos pos)] with m each small
  intro hm J adm
  obtain ⟨ker, ⟨X,rad⟩, cost, lists⟩ := (iff_estimates J words q).mp adm
  have ha := ChartCore.matrix_isAlt J two
  have hn := ha.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun x hx => LinearMap.ker_eq_bot'.mp ker x (LinearMap.ext hx))
  exact form_rates_of_shortfall J two hn X hm q τ (each hm J two hn X rad cost lists) rad small.le

end Nonadditivity.SMRowShortfall
