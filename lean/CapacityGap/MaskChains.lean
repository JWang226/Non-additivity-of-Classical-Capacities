import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Telescope a finite cost over the additional coordinates of two masks. -/
noncomputable section
namespace Nonadditivity.MaskChains
variable {I : Type*} [DecidableEq I]
open Finset

theorem nested_cost (f : Finset I → ℝ) (C : ℝ) (step : ∀ (a : Finset I) i, i ∉ a →
    0 ≤ f (insert i a)-f a ∧ f (insert i a)-f a ≤ C)
    (s t : Finset I) (sub : s ⊆ t) :
    0 ≤ f t - f s ∧ f t - f s ≤ ((t.card-s.card : ℕ):ℝ)*C := by
  induction t using Finset.strongInductionOn
  rename_i t ih
  by_cases eq : s=t
  · simp [eq]
  obtain ⟨i,hi,sub'⟩ := ssubset_iff_exists_subset_erase.mp (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  have first := ih _ (erase_ssubset hi) sub'
  have next := step (t.erase i) i (notMem_erase _ _)
  rw [insert_erase hi] at next
  have hcard := card_erase_add_one hi
  have hsub := card_le_card sub'
  have shift : ((t.card-s.card:ℕ):ℝ)=(((t.erase i).card-s.card:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : t.card-s.card=(t.erase i).card-s.card+1)
  rw [shift,add_mul,one_mul]
  constructor <;> linarith only [first.1,first.2,next.1,next.2]

end Nonadditivity.MaskChains
