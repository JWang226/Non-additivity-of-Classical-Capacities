import CapacityGap.BlockRecovery

/-! Conditioning on prefixes of blocks for the independent-row argument.
All conditional states are barycentres of the same ensemble. -/
noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] in
/-- The cq chain rule, with a cost attached to each word of each block. -/
theorem prefix_information {n : ℕ} (V : Fin n → Type*) [∀ j,Fintype (V j)]
    [∀ j,DecidableEq (V j)] (f : ∀ j, X → V j)
    (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (cost : Fin n → X → ℝ)
    (localBound : ∀ j s, 0 < mass w s →
      mass w s * (0.32 * shannon (prob w s (f j)) -
        ((posterior w hw ρ s).vonNeumann -
          ∑ y, prob w s (f j) y * (posterior w hw ρ (cell s (f j) y)).vonNeumann))
        ≤ ∑ x ∈ s,w x * cost j x) :
    0.32 * shannon w - (∑ x,w x * ∑ j,cost j x) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  let D (s : Finset X) := score w hw ρ s + (1/3 - 0.32) * weightedEntropy w s
  have zero (s : Finset X) (h : mass w s = 0) : D s = 0 := by
    have hz (x) (hx : x ∈ s) : w x = 0 := le_antisymm
      (h ▸ (single_le_sum (f := w) (fun y _ => hw y) hx : w x ≤ mass w s)) (hw x)
    have wz : weightedEntropy w s = 0 := by
      simp only [weightedEntropy, h, zero_mul]
      rw [sum_eq_zero (fun x hx => by rw [hz x hx, zero_mul]),sub_self]
    simp [D,TreeNodes.zero_score w hw ρ s h,wz]
  have leaf (s : Finset X) (h : s.card ≤ 1) : 0 ≤ D s := by
    rcases s.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · exact (zero s (by simp [he,mass])).ge
    · have single : s = {x} := Finset.Subset.antisymm
          (fun y hy => mem_singleton.mpr ((card_le_one.mp h) y hy x hx)) (singleton_subset_iff.mpr hx)
      simp [single,D,TreeNodes.singleton_score,weightedEntropy,mass]
  have node (j : Fin n) (s : Finset X) :
      (∑ y,D (cell s (f j) y)) - (∑ x ∈ s,w x*cost j x) ≤ D s := by
    by_cases h : 0 < mass w s
    · have chain := score_chain w hw ρ s (f j) h
      have entropy := entropy_chain w s (f j) h
      have info := localBound j s h
      simp only [D,sum_add_distrib,← mul_sum]
      nlinarith only [chain,info,entropy]
    · have z : mass w s = 0 := le_antisymm (le_of_not_gt h) (sum_nonneg fun x _ => hw x)
      have cz (y : V j) : mass w (cell s (f j) y) = 0 :=
        le_antisymm (z ▸ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hw x) :
          mass w (cell s (f j) y) ≤ mass w s)) (sum_nonneg fun x _ => hw x)
      have wz (x) (hx : x ∈ s) : w x = 0 := le_antisymm
        (z ▸ (single_le_sum (f := w) (fun y _ => hw y) hx : w x ≤ mass w s)) (hw x)
      have free : (∑ x ∈ s,w x*cost j x) = 0 := sum_eq_zero fun x hx => by rw [wz x hx,zero_mul]
      simp only [zero _ z,fun y => zero _ (cz y),sum_const_zero,free,sub_zero,le_refl]
  have total := BlockRecovery.sum_questions D leaf n V f (fun j x => w x*cost j x) node
    univ (fun x _ y _ => inj x y)
  have norm : mass w univ = 1 := hs
  have wentropy : weightedEntropy w univ = shannon w := by simp [weightedEntropy,norm,shannon]
  simp only [D,score,norm,one_mul,posterior_univ w hw ρ hs,wentropy,← mul_sum] at total
  linarith only [total]

end Nonadditivity.SMRows
