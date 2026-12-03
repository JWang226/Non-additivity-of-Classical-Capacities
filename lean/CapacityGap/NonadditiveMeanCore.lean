import CapacityGap.BlockAveraging
import CapacityGap.LocalChart

/-! Completing coordinate masks when the hypothesis bounds only the expected
dimension of the radical of a one-use mask. The same completion rule is
used at every blocklength. -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative
open scoped Classical MatrixOrder ComplexOrder

/-- Number of coordinates added to a mask. -/
def added {m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin m → Bool) : ℝ :=
  ((C b).card - (Collision.trueSites b).card : ℕ)

/-- Expected completion cost is exactly additive over copies, with no
pointwise upper bound on the costs. -/
theorem block_mean {m : ℕ} (C : (Fin m → Bool) → Finset (Fin m))
    (inc : ∀ b, Collision.trueSites b ⊆ C b) (n : ℕ) (l : ℝ) :
    mean (added (LocalChart.complete (n := n) C)) l = n * mean (added C) l := by
  have point (b : Fin (n*m) → Bool) :
      added (LocalChart.complete C) b = ∑ j, added C (LocalChart.sectionMask b j) := by
    have card : (Collision.trueSites b).card =
        ∑ j, (Collision.trueSites (LocalChart.sectionMask b j)).card :=
      LocalChart.count_blocks (fun i => b i = true)
    unfold added
    rw [Nat.cast_sub (card_le_card (LocalChart.contains inc b)), LocalChart.complete_card, card]
    simp_rw [Nat.cast_sub (card_le_card (inc _))]
    push_cast
    rw [sum_sub_distrib]
  have commute (f : Fin n → (Fin (n*m) → Bool) → ℝ) :
      mean (fun b => ∑ j, f j b) l = ∑ j, mean (f j) l := by
    simp only [mean, mul_sum]
    rw [sum_comm]
  rw [show added (LocalChart.complete (n := n) C) =
      (fun b => ∑ j, added C (LocalChart.sectionMask b j)) from funext point, commute]
  change (∑ j, mean (fun b => added C (BlockAveraging.rows n m b j)) l) = _
  simp only [BlockAveraging.marginal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mean_mono {m : ℕ} {l : ℝ} (hl : l ∈ Set.Icc 0 1)
    {f g : (Fin m → Bool) → ℝ} (h : ∀ b, f b ≤ g b) : mean f l ≤ mean g l :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (prod_nonneg fun i _ => by
    cases b i <;> simp [bit, hl.1, sub_nonneg.mpr hl.2])

/-- Under the manuscript's one-use mean-radical hypothesis, a single rule
gives nonsingular coordinate cores and expected total cost at most
`n * √m` for every blocklength `n`. -/
theorem complete_of_mean {m : ℕ} {K : Type*} [Field K]
    (B : LinearMap.BilinForm K (Fin m → K)) (hB : B.IsRefl) (hn : B.SeparatingLeft)
    {l : ℝ} (hl : l ∈ Set.Icc 0 1)
    (hmean : mean (fun b => (Module.finrank K (CoreCompletion.radical B
      (CoreCompletion.maskSpan (Pi.basisFun K (Fin m)) (Collision.trueSites b))) : ℝ)) l ≤
        Real.sqrt m) :
    ∃ C : (Fin m → Bool) → Finset (Fin m), (∀ b, Collision.trueSites b ⊆ C b) ∧
      (∀ b, CoreCompletion.radical B (CoreCompletion.maskSpan (Pi.basisFun K (Fin m)) (C b)) = ⊥) ∧
      (∀ n : ℕ, mean (added (LocalChart.complete (n := n) C)) l ≤ n * Real.sqrt m) := by
  choose C inc hreg size using fun b => CoreCompletion.completeMask (Pi.basisFun K (Fin m)) B hB hn
    (Collision.trueSites b)
  refine ⟨C, inc, hreg, fun n => ?_⟩
  rw [block_mean C inc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (mean_mono hl fun b => ?_) hmean
  unfold added
  exact_mod_cast (Nat.sub_le_of_le_add (by simpa only [Nat.add_comm] using size b))

/-- The local tests charge the total number of added coordinates divided by
the total number of coordinates. Their completion rate is bounded uniformly
in the blocklength and in the input state. -/
theorem physical_rate {p n m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (D : PhysicalSprinkling.System p (n*m) d) (hN : 0 < n*m)
    (ρ : Entropy.DensityMatrix d) (hρ : ρ.matrix.PosDef)
    (C : (Fin m → Bool) → Finset (Fin m)) (inc : ∀ b, Collision.trueSites b ⊆ C b)
    (l : ℝ) (hmean : mean (added (LocalChart.complete (n := n) C)) l ≤ n * Real.sqrt m) :
    (LocalChart.input D hN ρ hρ (LocalChart.complete C) (LocalChart.contains inc)).completionRate l ≤
      1 / Real.sqrt m := by
  change mean (added (LocalChart.complete (n := n) C)) l / ((n*m : ℕ) : ℝ) ≤ _
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_left hN)
  have hs := Real.sqrt_pos.2 hm
  rw [div_le_div_iff₀ (by exact_mod_cast hN) hs, one_mul, Nat.cast_mul]
  calc
    _ ≤ (n * Real.sqrt m) * Real.sqrt m := mul_le_mul_of_nonneg_right hmean hs.le
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hm.le]

end Nonadditivity.NonadditiveMeanCore
