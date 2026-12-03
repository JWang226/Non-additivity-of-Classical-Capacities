import CapacityGap.NonadditiveAdmissibleBridge
import CapacityGap.NonadditiveRadialProbability
import CapacityGap.NonadditiveEven
import CapacityGap.NonadditiveListProbability
import CapacityGap.NonadditiveMeanRadicalProbability

/-! The finite event counted here is the admissibility predicate on the
original even-dimensional space, including all of its list tests. -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open Filter Finset QualitativeParameters
open scoped Classical Topology

private theorem subtract_exceptions {α : Type*} [Fintype α] [DecidableEq α]
    (G A E R : Finset α) (cover : ∀ x ∈ G, x ∉ E → x ∉ R → x ∈ A) :
    (G.card:ℝ)/Fintype.card α-(E.card:ℝ)/Fintype.card α-(R.card:ℝ)/Fintype.card α ≤
      (A.card:ℝ)/Fintype.card α := by
  have sub : G ⊆ (A∪E)∪R := by
    intro x hx
    by_cases hr : x ∈ R
    · exact mem_union_right _ hr
    by_cases he : x ∈ E
    · exact mem_union_left _ (mem_union_right _ he)
    exact mem_union_left _ (mem_union_left _ (cover x hx he hr))
  have count := (card_le_card sub).trans ((card_union_le (A∪E) R).trans
    (Nat.add_le_add_right (card_union_le A E) R.card))
  have count' : (G.card:ℝ) ≤ A.card+E.card+R.card := by exact_mod_cast count
  have mass := div_le_div_of_nonneg_right count' (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)
  rw [add_div,add_div] at mass
  linarith only [mass]

/-- The fraction of all alternating forms in dimension 2k which satisfy the
four manuscript requirements is at least 1 − p/(p²−1) − o(1) at fixed p. -/
theorem probability (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p:ℝ))
    (tolerance : ℝ) (ht : 0 < tolerance) :
    ∀ᶠ k : ℕ in atTop,
      1-(p:ℝ)/((p:ℝ)^2-1)-tolerance ≤
        ((univ.filter (fun J : Forms p (2*k) => Admissible J (wordBound p))).card:ℝ)/
          Fintype.card (Forms p (2*k)) := by
  obtain ⟨q⟩ := bounds p big
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  have pp : 32768 < p := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<p by exact_mod_cast (Fact.out : p.Prime).pos)
    exact_mod_cast (show (32768:ℝ)<p by linarith only [h,big])
  have grow : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id
  obtain ⟨err,herr,base⟩ := NonadditiveForm.good_probability p (by linarith only [big])
  let el (k : ℕ) := ((NonadditiveList.exceptional p (2*k)).card:ℝ)/Fintype.card (Forms p (2*k))
  let er (k : ℕ) := NonadditiveMeanRadicalProbability.exceptionalFraction p (2*k) q.l
  have lists : Tendsto el atTop (𝓝 0) := (NonadditiveList.exceptional_tendsto p big).comp grow
  have radicals : Tendsto er atTop (𝓝 0) :=
    NonadditiveMeanRadicalProbability.exceptional_tendsto pp grow (fun _ => q.l) (fun _ => hl)
  have small : Tendsto (fun k => err k+el k+er k) atTop (𝓝 0) := by
    simpa only [add_zero] using (herr.add lists).add radicals
  filter_upwards [small.eventually_lt_const ht,eventually_gt_atTop 0,NonadditiveForm.good_single_moment p q]
    with k hsmall hk moment
  let A := univ.filter (fun J : Forms p (2*k) => Admissible J (wordBound p))
  let R := NonadditiveMeanRadicalProbability.good p (2*k) q.l
  have cover (J : Forms p (2*k)) (hj : J ∈ NonadditiveForm.good p k)
      (hL : J ∉ NonadditiveList.exceptional p (2*k)) (hR : J ∉ Rᶜ) : J ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, (iff_estimates J (wordBound p) q).2 ?_⟩
    have ker : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ := by
      simpa [ChartCore.singular] using (NonadditiveForm.mem_good.mp hj).1
    obtain ⟨_,⟨X⟩,allX⟩ := moment J hj
    have radical : J ∈ R := by
      by_contra h
      exact hR (mem_compl.mpr h)
    refine ⟨ker,⟨X,allX X⟩,NonadditiveMeanRadicalProbability.mem_good.mp radical,?_⟩
    by_contra failed
    exact hL (mem_filter.mpr ⟨mem_univ _,failed⟩)
  have count := subtract_exceptions (NonadditiveForm.good p k) A (NonadditiveList.exceptional p (2*k)) Rᶜ cover
  change ((NonadditiveForm.good p k).card:ℝ)/Fintype.card (Forms p (2*k))-el k-er k ≤ _ at count
  exact le_trans (by linarith only [base k hk,hsmall]) count

end Nonadditivity.NonadditiveAdmissibility
