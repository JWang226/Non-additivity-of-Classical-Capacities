import CapacityGap.NonadditiveAdmissibleBridge
import CapacityGap.NonadditiveFrameShortfall
import CapacityGap.NonadditiveFormTypical

/-! The deterministic part of the manuscript's quantitative theorem, with
its given form and fixed word cutoff. -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open Filter Topology LocalChart CoreTensor QualitativeParameters Dilation
open scoped Classical Matrix

/-- The same margin works for every admissible form and each Weyl representation
satisfying the stated moment, before choosing either blocklength or input. -/
theorem uniform_mask (p : ℕ) [Fact p.Prime] (q : Bounds p) (big : 10^8 ≤ q.L)
    (words : ℕ) (positive : 0 < words) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, ∀ (hm : Even m) (J : Forms p m)
      (two : (2 : ZMod p) ≠ 0) (hn : (ChartCore.matrix J).toBilin'.Nondegenerate)
      (X : Representation (ChartCore.matrix J).toBilin' (Fin (p^(m/2)))),
      SingleMoment _ X q.u (dilationCeiling q + (m:ℝ)^(-(1/8:ℝ))) →
      NonadditiveMeanRadicalProbability.meanRadical J q.l ≤ Real.sqrt m → NonadditiveList.OnForm J words →
      MaskShortfall J two hn X hm q.l (maskCeiling q) τ := by
  obtain ⟨τ,pos,tail⟩ := NonadditiveFrameShortfall.uniform q big words
  refine ⟨τ,pos,?_⟩
  filter_upwards [tail] with m each
  intro hm J two hn X moment cost lists
  let B := (ChartCore.matrix J).toBilin'
  have ha : B.IsAlt := ChartCore.matrix_isAlt J two
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  obtain ⟨C,inc,reg,bound⟩ := NonadditiveMeanCore.complete_of_mean B ha.isRefl hn.1 hl cost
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
  exact each F estimates

theorem form_rates (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p:ℝ)) (words : ℕ)
    (positive : 0 < words) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ m : ℕ in atTop, Even m → ∀ J : Forms p m,
      Admissible J words → FormRates p m τ J := by
  let q := Classical.choice (QualitativeParameters.bounds p big)
  have two := NonadditiveForm.two_ne_zero (p := p) (by linarith only [big])
  obtain ⟨τ,pos,tail⟩ := uniform_mask p q (q.L_eq ▸ big) words positive
  have zero : Tendsto (fun m : ℕ => (m:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop
  refine ⟨τ,pos,?_⟩
  filter_upwards [tail, zero.eventually_lt_const (half_pos pos)] with m each small
  intro hm J adm
  obtain ⟨ker, ⟨X,rad⟩, cost, lists⟩ := (iff_estimates J words q).mp adm
  have ha := ChartCore.matrix_isAlt J two
  have hn := ha.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun x hx => LinearMap.ker_eq_bot'.mp ker x (LinearMap.ext hx))
  exact form_rates_of_shortfall J two hn X hm q τ
    (each hm J two hn X rad cost lists) rad small.le

end Nonadditivity.NonadditiveAdmissibility
