import CapacityGap.NonadditiveEvenSize
import CapacityGap.NonadditiveFormExtension

/-! The probability that an even-dimensional form admits a physical square extension. -/

noncomputable section
namespace Nonadditivity.NonadditiveForm

open Filter Topology Finset LocalChart
open scoped Classical

/-- The loss beyond the singular fraction tends to zero. The finite bound
compares the exceptional square forms with their nonsingular principal blocks. -/
theorem good_fraction (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (big : 2000 ≤ Real.log (p : ℝ)) :
    (1-(p:ℝ)/((p:ℝ)^2-1)) - error p (nextIndex k)/(1-(p:ℝ)/((p:ℝ)^2-1)) ≤
      ((good p k).card : ℝ)/Fintype.card (Forms p (2*k)) := by
  classical
  let g := nextIndex k
  let m := 2*k
  let M := 2*g^2
  let e := inclusion k
  let N := (ChartCore.singular (ZMod p) m)ᶜ
  let extendsToChart (J : Forms p m) := ∃ A : Chart p g, restrict e A.J = J
  let B := N.filter fun J => ¬extendsToChart J
  let large := univ.filter fun J : Forms p M =>
    restrict e J ∈ B ∧ J ∉ ChartCore.singular (ZMod p) M
  let c := 1-(p:ℝ)/((p:ℝ)^2-1)
  let C : ℝ := Fintype.card (Forms p m)
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have cp : 0 < c := by
    apply sub_pos.mpr
    exact (div_lt_one (by nlinarith : 0 < (p:ℝ)^2-1)).mpr (by nlinarith)
  have hC : 0 < C := by dsimp [C]; positivity
  have hg : 0 < g := Nat.succ_pos _
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have sub : large ⊆ exceptional p g := by
    intro J mem
    obtain ⟨bad, ns⟩ := (mem_filter.mp mem).2
    refine mem_filter.mpr ⟨mem_univ _, ns, ?_⟩
    rintro ⟨A,eq⟩
    exact (mem_filter.mp bad).2 ⟨A, congrArg (restrict e) eq⟩
  have bound := nonsingular_extensions e hM (even_two_mul (g^2)) (two_ne_zero big) B
    (fun J hJ => mem_compl.mp (mem_filter.mp hJ).1)
  change c * ((B.card:ℝ)/C) ≤ (large.card:ℝ)/Fintype.card (Forms p M) at bound
  have subset_mass := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card sub) : (_:ℝ) ≤ _) (show (0:ℝ) ≤ Fintype.card (Forms p M) by positivity)
  have bad_mass : (B.card:ℝ)/C ≤ error p g / c :=
    (le_div_iff₀ cp).mpr (by rw [mul_comm]; exact bound.trans (subset_mass.trans (exceptional_fraction p g hg big)))
  have good_filter : N.filter extendsToChart = good p k := by
    ext J
    simp only [N, mem_filter, mem_compl, mem_good, extendsToChart, m, g, e]
  have partition := card_filter_add_card_filter_not (s:=N) (p:=extendsToChart)
  rw [good_filter] at partition
  have nonsingular_mass : ((good p k).card:ℝ)/C + (B.card:ℝ)/C =
      1 - ((ChartCore.singular (ZMod p) m).card:ℝ)/C := by
    rw [← add_div, ← Nat.cast_add, partition, Finset.card_compl,
      Nat.cast_sub (Finset.card_le_univ _), sub_div]
    change C/C-_ = _
    rw [div_self hC.ne']
  have singular_mass := singular_fraction hm (even_two_mul k) (two_ne_zero big)
  change ((ChartCore.singular (ZMod p) m).card:ℝ)/C ≤ (p:ℝ)/((p:ℝ)^2-1) at singular_mass
  change c - error p g / c ≤ ((good p k).card:ℝ)/C
  dsimp only [c] at *
  linarith only [nonsingular_mass, bad_mass, singular_mass]

/-- For a uniform alternating form on (2k) coordinates, the probability
of having a suitable square extension is at least the manuscript's
(1-p/(p^2-1)-o(1)) at each fixed sufficiently large prime. -/
theorem good_probability (p : ℕ) [Fact p.Prime] (big : 2000 ≤ Real.log (p : ℝ)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ k, 0<k →
      1 - (p:ℝ)/((p:ℝ)^2-1) - err k ≤ ((good p k).card:ℝ)/Fintype.card (Forms p (2*k)) := by
  let c := 1 - (p:ℝ)/((p:ℝ)^2-1)
  have pos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp : 64 < p := by
    exact_mod_cast (show (64:ℝ) < p by linarith only [big, Real.log_le_sub_one_of_pos pos])
  refine ⟨fun k => error p (nextIndex k)/c, ?_, fun k hk => good_fraction p k hk big⟩
  simpa only [Function.comp_apply, zero_div] using
    ((error_tendsto hp).comp nextIndex_tendsto).div_const c

end Nonadditivity.NonadditiveForm
