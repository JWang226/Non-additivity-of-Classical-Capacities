import CapacityGap.DeterministicCatalogueCounting
import CapacityGap.DeterministicChannelsPartition

/-! Actual channel products in the fixed coordinate order of the entry oracle. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset ActualConsequences Channels Operational RegularizedHolevo
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- The order is independent of every goodness test: all ranks in each complete
cycle, then the standard two-coordinate padding pairs. -/
def orderedBlocks (p H : ℕ) [Fact p.Prime] : List (WeylBlock p) :=
  let h := halfWidth p H
  let oneCycle := List.ofFn (fun i : Fin (count p h) => WeylBlock.mk h (catalogue p h i))
  (List.replicate (copies p H) oneCycle).flatten ++
    List.replicate (paddingPairs p H) ⟨1,paddingForm p⟩

private theorem sum_weights (H : ℕ) (w : WeylBlock p → ℕ) :
    ((orderedBlocks p H).map w).sum =
      copies p H * ∑ k : Fin (count p (halfWidth p H)), w ⟨halfWidth p H,catalogue p _ k⟩ +
      paddingPairs p H * w ⟨1,paddingForm p⟩ := by
  simp [orderedBlocks, List.map_flatten, List.sum_flatten, List.sum_replicate, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

theorem ordered_size (p H : ℕ) [Fact p.Prime] :
    ((orderedBlocks p H).map WeylBlock.size).sum = 2*H := by
  rw [sum_weights]
  simpa [WeylBlock.size, Nat.mul_assoc] using size p H

theorem ordered_dimensions (p H : ℕ) [Fact p.Prime] (two : (2:ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let X := orderedBlocks p H
    let P := maskProduct X two l lo hi
    let Q := dilationProduct X two
    Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
      Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H) := by
  simpa only [ordered_size] using product_dimensions (orderedBlocks p H) two l lo hi

end Nonadditivity.DeterministicCatalogue
