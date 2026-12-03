import CapacityGap.FixedShortfall

/-! Uniformity in the choice of the finite chart and the random-form estimates. -/

noncomputable section
namespace Nonadditivity.NonadditiveForm

open Filter Topology LocalChart QualitativeParameters Finset
open scoped Classical

private theorem shortfall_mono {p g : ℕ} [Fact p.Prime] {A : Chart p g}
    {l B ε δ : ℝ} (le : δ ≤ ε) (good : A.shortfall l B ε) :
    A.shortfall l B δ := by
  intro n ρ
  exact (good n ρ).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left le _) (Nat.cast_nonneg _))

/-- One margin works for every sufficiently large square chart satisfying
the three physical estimates, even if the chart, input and blocklength
are all chosen adversarially. -/
theorem uniform_shortfall (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p : ℝ))
    (Q : Bounds p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop, ∀ A : Chart p (j+1),
      A.shortfall Q.l (Q.l * Q.theta - Real.log (1 + Q.k*Q.u^2)/2) ε := by
  classical
  let B := Q.l * Q.theta - Real.log (1 + Q.k*Q.u^2)/2
  by_contra failure
  have bad (n k : ℕ) : ∃ j ≥ k, ∃ A : Chart p (j+1),
      ¬ A.shortfall Q.l B (1 / ((n : ℝ) + 1)) := by
    by_contra! avoid
    exact failure ⟨_, by positivity, eventually_atTop.2 ⟨k, avoid⟩⟩
  choose pick ge witness using bad
  let j : ℕ → ℕ := Nat.rec (pick 0 0) (fun n prev => pick (n+1) (prev+1))
  have mono : StrictMono j := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (j i)) (ge (i+1) (j i+1))
  have choice (i : ℕ) : ∃ A : Chart p (j i+1),
      ¬ A.shortfall Q.l B (1 / ((i : ℝ) + 1)) := by
    cases i with
    | zero => exact witness 0 0
    | succ i => exact witness (i+1) (j i+1)
  choose A hA using choice
  let chart (k : ℕ) : Chart p (k+1) :=
    @dite (Chart p (k+1)) (∃ i : ℕ, j i = k) (Classical.propDecidable _)
      (fun hit => cast (congrArg (fun b : ℕ => Chart p (b+1)) hit.choose_spec) (A hit.choose))
      (fun _ => Classical.choice (select p (k+1) (Nat.succ_pos _) (by linarith only [big])))
  have at_index (i : ℕ) : chart (j i) = A i := by
    have hit : ∃ k, j k = j i := ⟨i, rfl⟩
    have same (k : ℕ) (eq : j k = j i) :
        cast (congrArg (fun b : ℕ => Chart p (b+1)) eq) (A k) = A i := by
      obtain rfl := mono.injective eq
      rfl
    simp only [chart, dif_pos hit]
    exact same hit.choose hit.choose_spec
  have large : 10^8 ≤ Q.L := Q.L_eq ▸ big
  obtain ⟨ε, positive, tail⟩ :=
    ShortfallLimit.uniform Q large (FixedShortfall.physical Q large) chart
  have small := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const positive
  obtain ⟨i, good, error⟩ := ((mono.tendsto_atTop.eventually tail).and small).exists
  rw [at_index] at good
  exact hA i (shortfall_mono error.le good)

/-- Counting only nonzero radical vectors gives the manuscript's singular
fraction \(p/(p^2-1)\) in every positive even dimension. -/
theorem singular_fraction {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (even : Even m) (two : (2 : ZMod p) ≠ 0) :
    ((ChartCore.singular (ZMod p) m).card : ℝ) /
      Fintype.card (RandomForm.UpperPairs (Fin m) → ZMod p) ≤ (p : ℝ) / ((p : ℝ)^2 - 1) := by
  classical
  let Form := RandomForm.UpperPairs (Fin m) → ZMod p
  let Word := Fin m → ZMod p
  let C : ℝ := Fintype.card Form
  let R (J : Form) := LinearMap.ker (ChartCore.matrix J).toBilin'
  let rad (J : Form) : Finset Word := univ.filter fun x => x ∈ R J
  let hits (x : Word) : Finset Form := univ.filter fun J => x ∈ R J
  have hC : 0 < C := by dsimp [C]; positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have exchange : (∑ J : Form, ((rad J).card : ℝ)/C) =
      ∑ x : Word, ((hits x).card : ℝ)/C := by
    rw [← sum_div, ← sum_div]
    congr 1
    simp only [rad, hits, Finset.natCast_card_filter]
    exact Finset.sum_comm
  have point (x : Word) : ((hits x).card : ℝ)/C ≤ 1/(p : ℝ)^(m-1) + (if x=0 then 1 else 0) := by
    by_cases hz : x = 0
    · simp [hz, hits, C, hC.ne', Nat.cast_nonneg]
    · rw [if_neg hz, add_zero]
      simpa only [ZMod.card] using ChartCore.fixed_vector_probability x hz
  have upper : (∑ J : Form, ((rad J).card : ℝ)/C) ≤ (p : ℝ) + 1 := by
    rw [exchange]
    apply (sum_le_sum (fun x _ => point x)).trans
    have hpPow : (p : ℝ)^m = (p : ℝ)^(m-1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    have one : (∑ x : Word, if x=0 then (1:ℝ) else 0) = 1 := by
      change (∑ x : Fin m → ZMod p, if x=0 then (1:ℝ) else 0) = 1
      simp
    rw [sum_add_distrib, one, sum_const, card_univ, nsmul_eq_mul]
    simp only [Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, hpPow]
    field_simp
    exact le_rfl
  have card_rad (J : Form) : (rad J).card = Fintype.card (R J) := by
    rw [Fintype.card_of_subtype (rad J)]
    simp [rad]
  have lower (J : Form) :
      1 + (if J ∈ ChartCore.singular (ZMod p) m then (p : ℝ)^2 - 1 else 0) ≤
      ((rad J).card : ℝ) := by
    split_ifs with hJ
    · have nz : R J ≠ ⊥ := (mem_filter.mp hJ).2
      have pos : Module.finrank (ZMod p) (R J) ≠ 0 :=
        fun he => nz (Submodule.finrank_eq_zero.mp he)
      have ev := ChartCore.even_nullity (ChartCore.matrix_isAlt J two) two
        (by simpa [Word] using even : Even (Module.finrank (ZMod p) Word))
      change Even (Module.finrank (ZMod p) (R J)) at ev
      obtain ⟨k, eq⟩ := ev
      have rank : 2 ≤ Module.finrank (ZMod p) (R J) := by omega
      rw [card_rad, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
      have bound := Nat.pow_le_pow_right (Fact.out : p.Prime).pos rank
      simpa only [add_sub_cancel, Nat.cast_pow] using (Nat.cast_le.mpr bound : ((p^2 : ℕ) : ℝ) ≤ _)
    · rw [card_rad, add_zero]
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (R J))
  have sum_lower := (Finset.sum_le_sum (s := Finset.univ) fun J _ =>
    div_le_div_of_nonneg_right (lower J) hC.le).trans upper
  rw [← sum_div, sum_add_distrib, ← sum_filter] at sum_lower
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter] at sum_lower
  change (C + _)/C ≤ (p : ℝ)+1 at sum_lower
  change _ / C ≤ _
  apply (le_div_iff₀ (by nlinarith : (0 : ℝ) < (p : ℝ)^2 - 1)).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hC).2
  linarith only [(div_le_iff₀ hC).mp sum_lower]

end Nonadditivity.NonadditiveForm
