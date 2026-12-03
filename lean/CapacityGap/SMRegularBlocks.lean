import CapacityGap.NonadditiveMeanCoreExceptional
import CapacityGap.IntegratedRecovery

/-! The regular blocks used in the SM have at least m/4 queries and at most
2tm sparse additions. The sharper concentration estimate for a smaller set
of blocks also controls the exceptional fraction for these exact cutoffs. -/

noncomputable section
namespace Nonadditivity.SMRows
open Finset Filter LocalChart MaskDerivative PhysicalSprinkling
open scoped Classical Topology

private abbrev Mask (m : ℕ) := Fin m → Bool

def regularBlocks {m n : ℕ} (t : ℝ) (C : Mask m → Finset (Fin m))
    (b c : Mask (n*m)) : Finset (Fin n) :=
  univ.filter fun j =>
    let a := RegularMasks.color (bits (C (sectionMask b j))) (sectionMask c j)
    (m:ℝ)/4 ≤ (SchurRectangle.positions a 2).card ∧
      ((SchurRectangle.positions a 1).card : ℝ) ≤ 2*t*m

theorem regular_inclusion {m n p : ℕ} (hL : 0 < Real.log p)
    (C : Mask m → Finset (Fin m)) (b c : Mask (n*m)) :
    NonadditiveMeanCore.regularBlocks p C b c ⊆ regularBlocks (15/Real.log p) C b c := by
  intro j hj
  let a := RegularMasks.color (bits (C (sectionMask b j))) (sectionMask c j)
  have h : a ∈ SchurRectangle.regular p m := (mem_filter.mp hj).2
  obtain ⟨hq,hb⟩ := (mem_filter.mp h).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_, ?_⟩
  · change (m:ℝ)/4 ≤ (SchurRectangle.positions a 2).card
    linarith only [hq, Nat.cast_nonneg (α:=ℝ) m]
  · change ((SchurRectangle.positions a 1).card:ℝ) ≤ 2*(15/Real.log p)*m
    apply (le_div_iff₀ hL).2 (show ((SchurRectangle.positions a 1).card : ℝ) * Real.log p ≤ 30*m from
      by linarith only [hb,Nat.cast_nonneg (α:=ℝ) m]) |>.trans_eq
    ring

/-- With the SM cutoffs, the expected fraction of irregular blocks tends to
zero for every sequence of blocklengths, for the fixed value of p. -/
theorem regular_complement_cofinal {p : ℕ} (m n : ℕ → ℕ) (sizes : Tendsto m atTop atTop)
    (hn : ∀ i, 0 < n i) (C : ∀ i, Mask (m i) → Finset (Fin (m i)))
    (inc : ∀ i b, Collision.trueSites b ⊆ C i b)
    (l : ℝ) (low : 0.49 ≤ l) (high : l ≤ 0.51) (large : 10^8 ≤ Real.log (p:ℝ))
    (completion : ∀ i, mean (NonadditiveMeanCore.added (C i)) l ≤ Real.sqrt (m i)) :
    Tendsto (fun i => RegularMasks.joint l (15/Real.log (p:ℝ)) (fun b c : Mask (n i*m i) =>
      ((regularBlocks (15/Real.log p) (C i) b c)ᶜ.card : ℝ))/(n i:ℝ)) atTop (𝓝 0) := by
  let L := Real.log (p:ℝ)
  have pos : 0 < L := by dsimp [L]; linarith only [large]
  have hl : l ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have ht : 15/L ∈ Set.Icc 0 1 := ⟨by positivity,
    (div_le_iff₀ pos).2 (by dsimp [L]; linarith only [large])⟩
  have nonneg (i : ℕ) : 0 ≤ RegularMasks.joint l (15/L) (fun b c : Mask (n i*m i) =>
      ((regularBlocks (15/L) (C i) b c)ᶜ.card : ℝ)) := by
    rw [← IntegratedRecovery.joint_const (s:=n i*m i) l (15/L) 0]
    exact MemoryBudget.mean_le hl fun _ => MemoryBudget.mean_le ht fun _ => Nat.cast_nonneg _
  refine squeeze_zero (fun i => div_nonneg (nonneg i) (Nat.cast_nonneg _)) (fun i => ?_)
    (NonadditiveMeanCore.exceptional_cofinal m n sizes hn C inc l low high large completion)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply MemoryBudget.mean_le hl
  intro b
  apply MemoryBudget.mean_le ht
  intro c
  exact Nat.cast_le.mpr (card_le_card (Finset.compl_subset_compl.mpr (regular_inclusion pos (C i) b c)))

end Nonadditivity.SMRows
