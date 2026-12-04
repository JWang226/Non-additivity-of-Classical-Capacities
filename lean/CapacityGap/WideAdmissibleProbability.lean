import CapacityGap.WideAdmissibleSize
import CapacityGap.CatalogueCurrentFrequency

/-! Finite and cofinal probability estimates for the same admissible forms as
in the single-form rate theorem. -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility
open DeterministicCatalogue Filter Finset
open scoped Classical Topology

/-- Among all alternating forms, the loss beyond singularity is at most 3/m
at this sufficient width. The moment in the predicate holds at every power. -/
theorem wide_finite_probability {p m : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (hm : Even m) (size : p^16 ≤ m) :
    1-(p:ℝ)/((p:ℝ)^2-1)-3*(m:ℝ)⁻¹ ≤
      ((univ.filter (fun J : Forms p m => WideAdmissible J)).card:ℝ)/Fintype.card (Forms p m) := by
  classical
  let q := Classical.choice (QualitativeParameters.wide_bounds p big)
  have large : 400 ≤ m := (by decide : 400 ≤ 2^16).trans
    ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 16).trans size)
  have hn := NonadditiveForm.singular_fraction (show 0 < m by omega) hm (odd_characteristic big)
  have fail := current_unconditioned_failure big large hm ⟨q.u_pos.le,q.u_lt_one.le⟩
    (show q.l ∈ Set.Icc 0 1 from ⟨by linarith only [q.retention_lo],by linarith only [q.retention_hi]⟩)
  let S := ChartCore.singular (ZMod p) m
  let F := univ.filter fun J : Forms p m => ¬CurrentPasses q.u q.l J
  let A := univ.filter fun J : Forms p m => WideAdmissible J
  have cover : Aᶜ ⊆ S ∪ F := by
    intro J ha
    by_cases sing : J ∈ S
    · exact mem_union_left _ sing
    apply mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    intro pass
    have reg : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ := by
      simpa [S,ChartCore.singular] using sing
    exact (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _,wide_admissible_of_tests big size J q reg pass⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  let D : ℝ := Fintype.card (Forms p m)
  have dpos : 0 < D := by dsimp [D]; positivity
  have mass := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr count : ((Aᶜ.card:ℕ):ℝ) ≤ ((S.card+F.card:ℕ):ℝ)) dpos.le
  rw [card_compl,Nat.cast_sub (card_le_univ _),Nat.cast_add,sub_div,add_div] at mass
  change D/D - (A.card:ℝ)/D ≤ (S.card:ℝ)/D + (F.card:ℝ)/D at mass
  rw [div_self dpos.ne'] at mass
  change (S.card:ℝ)/D ≤ _ at hn
  change (F.card:ℝ)/D ≤ _ at fail
  change _ ≤ (A.card:ℝ)/D
  linarith only [mass,hn,fail]

theorem wide_probability (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (tolerance : ℝ) (ht : 0 < tolerance) :
    ∀ᶠ k : ℕ in atTop, 1-(p:ℝ)/((p:ℝ)^2-1)-tolerance ≤
      ((univ.filter fun J : Forms p (2*k) => WideAdmissible J).card:ℝ)/Fintype.card (Forms p (2*k)) := by
  filter_upwards [eventually_ge_atTop (max (p^16) ⌈3/tolerance⌉₊)] with k bound
  have width : p^16 ≤ 2*k := by omega
  have pos : 0 < ((2*k:ℕ):ℝ) := Nat.cast_pos.mpr ((pow_pos (Fact.out : p.Prime).pos 16).trans_le width)
  have len : 3/tolerance ≤ ((2*k:ℕ):ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (show ⌈3/tolerance⌉₊ ≤ 2*k by omega))
  have error : 3*((2*k:ℕ):ℝ)⁻¹ ≤ tolerance := by
    rw [←div_eq_mul_inv,div_le_iff₀ pos]
    exact (div_le_iff₀ ht).mp len |>.trans_eq (mul_comm _ _)
  exact (sub_le_sub_left error _).trans (wide_finite_probability big (even_two_mul k) width)

end Nonadditivity.NonadditiveAdmissibility
