import CapacityGap.CatalogueSharpFrequency
import CapacityGap.CurrentWeightedProbability
import CapacityGap.CatalogueCharacteristic

/-! Count the union of the norm, mask-completion and list failures under
conditioning on nonsingularity. The application supplies the norm tail. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

private theorem inv_two_pow_le_width {b : ℕ} (hb : 0 < b) :
    ((2 : ℝ)^b)⁻¹ ≤ (b : ℝ)⁻¹ := by
  have bound := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) b
  norm_num at bound
  exact inv_anti₀ (by exact_mod_cast hb) (by linarith)

/-- Any of the three physical tests can fail on at most 3/b of all alternating
forms. Nonsingularity is accounted for separately. -/
theorem current_unconditioned_failure {p b : ℕ} [Fact p.Prime]
    (big : 336 ≤ Real.log (p:ℝ)) (large : 400 ≤ b) (even : Even b)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    (((univ.filter (fun J : Forms p b => ¬CurrentPasses α l J)).card:ℝ) /
      Fintype.card (Forms p b)) ≤ 3*(b:ℝ)⁻¹ := by
  classical
  let A := univ.filter (fun J : Forms p b => sharpNormThreshold p b α ≤ ‖RandomMoment.radialOperator J α‖)
  let B := (NonadditiveMeanRadicalProbability.good p b l)ᶜ
  let C := NonadditiveList.weightedExceptional p b
  let total : ℝ := Fintype.card (Forms p b)
  have totalpos : 0 < total := by dsimp [total]; positivity
  have ppos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : 10^8 ≤ (p:ℝ) := by
    have expo := Real.pow_div_factorial_le_exp (Real.log (p:ℝ)) (by linarith only [big]) 5
    rw [Real.exp_log ppos] at expo
    norm_num [Nat.factorial] at expo
    nlinarith only [expo, pow_le_pow_left₀ (by norm_num : 0 ≤ (336:ℝ)) big 5]
  have bpos : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have invb := inv_two_pow_le_width (show 0 < b by omega)
  have aFrac : (A.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    apply (sharp_norm_failure even (by omega) ha).trans
    apply le_trans _ invb
    exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : (2:ℝ) ≤ p) b).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have two := odd_characteristic big
  have bFrac : (B.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    let k := b.sqrt/2
    have hlarge : 20 ≤ b.sqrt := Nat.le_sqrt'.2 large
    have hk : 10 ≤ k := by dsimp [k]; omega
    have hroot : b.sqrt+1 ≤ 2*k+2 := by dsimp [k]; omega
    have bound : b ≤ 5*(k^2) := by
      apply (Nat.lt_succ_sqrt' b).le.trans ((Nat.pow_le_pow_left hroot 2).trans ?_)
      nlinarith only [Nat.mul_le_mul_right k hk, hk]
    apply (NonadditiveMeanRadicalProbability.geometric_bound p b two large hl).trans
    apply le_trans _ invb
    have base : 32768/(p:ℝ) ≤ ((2:ℝ)^5)⁻¹ := by
      apply (div_le_iff₀ ppos).2
      norm_num
      linarith only [huge]
    calc
      _ ≤ (((2:ℝ)^5)⁻¹)^(k^2) := pow_le_pow_left₀ (by positivity) base _
      _ = ((2:ℝ)^(5*(k^2)))⁻¹ := by rw [inv_pow, pow_mul]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) bound)
  have cFrac : (C.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    apply (NonadditiveList.weighted_exceptional_fraction p b big).trans
    apply le_trans _ invb
    rw [show -10*(b:ℝ) = -((b:ℝ)*10) by ring, Real.exp_neg, Real.exp_nat_mul]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (10:ℝ)] : (2:ℝ) ≤ Real.exp 10) b
  let bad := univ.filter (fun J : Forms p b => ¬CurrentPasses α l J)
  have sub : bad ⊆ (A ∪ B) ∪ C := by
    intro J h
    have no := (mem_filter.mp h).2
    by_contra miss
    simp only [mem_union,not_or] at miss
    apply no
    change _ ∧ _ ∧ _
    refine ⟨le_of_not_ge (fun hn => miss.1.1 (mem_filter.mpr ⟨mem_univ _,hn⟩)), ?_, ?_⟩
    · exact NonadditiveMeanRadicalProbability.mem_good.mp (not_not.mp (fun ng => miss.1.2 (mem_compl.mpr ng)))
    · by_contra fail
      exact miss.2 (mem_filter.mpr ⟨mem_univ _,fail⟩)
  have bound : bad.card ≤ A.card + B.card + C.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A B) _))
  have sumFrac : (bad.card:ℝ)/total ≤ 3*(b:ℝ)⁻¹ := by
    have H := div_le_div_of_nonneg_right (Nat.cast_le.mpr bound : (bad.card:ℝ) ≤ _) totalpos.le
    push_cast at H
    rw [add_div,add_div] at H
    linarith only [H,aFrac,bFrac,cFrac]
  exact sumFrac

/-- Among nonsingular forms, the exceptional fraction satisfies the catalogue
bound. This estimate holds simultaneously for arbitrary weighted row laws at the 336 cutoff. -/
theorem current_failure_fraction {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (large : 400 ≤ b) (even : Even b) {α l : ℝ} (ha : α ∈ Set.Icc 0 1)
    (hl : l ∈ Set.Icc 0 1) :
    let N := (ChartCore.singular (ZMod p) b)ᶜ
    (((N.filter (fun J => ¬CurrentPasses α l J)).card:ℝ)/N.card) ≤ 8/Real.sqrt b := by
  intro N
  let total : ℝ := Fintype.card (Forms p b)
  have totalpos : 0 < total := by dsimp [total]; positivity
  have ppos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : 3 ≤ (p:ℝ) := by linarith only [big,Real.log_le_sub_one_of_pos ppos]
  have bpos : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have two := odd_characteristic big
  let bad := N.filter (fun J => ¬CurrentPasses α l J)
  have sub : bad ⊆ univ.filter (fun J => ¬CurrentPasses α l J) := filter_subset_filter _ (subset_univ _)
  have sumFrac : (bad.card:ℝ)/total ≤ 3*(b:ℝ)⁻¹ :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) totalpos.le).trans
      (current_unconditioned_failure big large even ha hl)
  have nons : 1/2 ≤ (N.card:ℝ)/total := by
    have singular := NonadditiveForm.singular_fraction (show 0 < b by omega) even two
    have phalf : (p:ℝ)/((p:ℝ)^2-1) ≤ 1/2 := by
      apply (div_le_iff₀ (by nlinarith only [sq_nonneg ((p:ℝ)-2),huge])).2
      nlinarith only [sq_nonneg ((p:ℝ)-2),huge]
    have H := singular.trans phalf
    change _ / total ≤ _ at H
    simp only [N,card_compl,Nat.cast_sub (card_le_univ _)]
    change 1/2 ≤ (total-_) / total
    rw [sub_div,div_self totalpos.ne']
    linarith
  have half := (le_div_iff₀ totalpos).mp nons
  have Npos : 0 < (N.card:ℝ) := by linarith
  change (bad.card:ℝ) / N.card ≤ _
  apply le_trans _ (show 6*(b:ℝ)⁻¹ ≤ 8 / Real.sqrt b from ?_)
  · apply (div_le_iff₀ Npos).2
    have H := (div_le_iff₀ totalpos).mp sumFrac
    have K := mul_le_mul_of_nonneg_left half (by positivity : (0:ℝ) ≤ 6*(b:ℝ)⁻¹)
    linarith only [K,H]
  · have sqrtB : Real.sqrt b ≤ b := by
      apply (Real.sqrt_le_iff).2
      have one : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      exact ⟨bpos.le, by simpa [pow_two] using mul_le_mul_of_nonneg_right one bpos.le⟩
    rw [div_eq_mul_inv]
    have := inv_anti₀ (Real.sqrt_pos.2 bpos) sqrtB
    nlinarith only [this, inv_pos.mpr (Real.sqrt_pos.2 bpos)]

end Nonadditivity.DeterministicCatalogue
