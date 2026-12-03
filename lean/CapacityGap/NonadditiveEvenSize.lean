import CapacityGap.NonadditiveFormTypical
import CapacityGap.NonadditiveFormRestriction

/-! Embed each even coordinate size into a square chart of asymptotically equal size. -/

noncomputable section
namespace Nonadditivity.NonadditiveForm

open Filter Topology Finset LocalChart
open scoped Classical

/-- The index of a square chart strictly larger than \(2k\). -/
def nextIndex (k : ℕ) := Nat.sqrt k + 1

theorem le_square (k : ℕ) : 2*k ≤ 2*(nextIndex k)^2 :=
  Nat.mul_le_mul_left 2 (Nat.lt_succ_sqrt' k).le

/-- Use the initial \(2k\) coordinate axes of the containing chart. -/
def inclusion (k : ℕ) : Fin (2*k) ↪o Fin (2*(nextIndex k)^2) :=
  Fin.castLEOrderEmb (le_square k)

theorem sqrt_tendsto : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop_atTop.mpr (fun b => ⟨b^2, fun _ hk => Nat.le_sqrt'.mpr hk⟩)

theorem nextIndex_tendsto : Tendsto nextIndex atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_succ (Nat.sqrt k)) sqrt_tendsto

theorem size_ratio :
    Tendsto (fun k : ℕ => ((2*(nextIndex k)^2 : ℕ) : ℝ) / ((2*k : ℕ) : ℝ)) atTop (𝓝 1) := by
  have inv := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp sqrt_tendsto
  have top : Tendsto (fun k : ℕ => (1 + 1/(k.sqrt : ℝ))^2) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((tendsto_const_nhds (x:=(1:ℝ))).add inv).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · filter_upwards [eventually_gt_atTop 0] with k hk
    apply (one_le_div (by positivity)).2
    exact_mod_cast le_square k
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have positive : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have root : (0 : ℝ) < k.sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr hk)
    have bound : (k.sqrt : ℝ)^2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
    calc
      ((2*(nextIndex k)^2 : ℕ) : ℝ) / ((2*k : ℕ) : ℝ) =
          ((k.sqrt : ℝ)+1)^2 / (k:ℝ) := by
            simp [nextIndex]
            ring
      _ ≤ ((k.sqrt : ℝ)+1)^2 / (k.sqrt : ℝ)^2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos root) bound
      _ = _ := by field_simp

/-- A successful smaller draw is nonsingular and has a square extension
carrying all three physical estimates. -/
def good (p k : ℕ) [Fact p.Prime] : Finset (Forms p (2*k)) :=
  univ.filter fun J => J ∉ ChartCore.singular (ZMod p) (2*k) ∧
    ∃ A : Chart p (nextIndex k), restrict (inclusion k) A.J = J

@[simp] theorem mem_good {p k : ℕ} [Fact p.Prime] {J : Forms p (2*k)} :
    J ∈ good p k ↔ J ∉ ChartCore.singular (ZMod p) (2*k) ∧
      ∃ A : Chart p (nextIndex k), restrict (inclusion k) A.J = J := by
  simp only [good, mem_filter, mem_univ, true_and]

end Nonadditivity.NonadditiveForm
