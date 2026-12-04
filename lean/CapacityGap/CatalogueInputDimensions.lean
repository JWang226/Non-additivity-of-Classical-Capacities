import CapacityGap.DeterministicCatalogueChannels

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
variable {p : ℕ} [Fact p.Prime]

private theorem input_counts_equal (xs : List (WeylBlock p)) (two : (2:ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    Fintype.card (maskProduct xs two l lo hi).Input = Fintype.card (dilationProduct xs two).Input := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change Fintype.card ((x.mask two l lo hi).Input × (maskProduct xs two l lo hi).Input) =
      Fintype.card ((x.dilation two).Input × (dilationProduct xs two).Input)
    simp only [Fintype.card_prod, ih]
    rfl

/-- Each of the two separately defined channel inputs has exactly p^H levels. -/
theorem ordered_input_dimensions (p H : ℕ) [Fact p.Prime] (two : (2:ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let xs := orderedBlocks p H
    Fintype.card (maskProduct xs two l lo hi).Input = p^H ∧
      Fintype.card (dilationProduct xs two).Input = p^H := by
  intro xs
  have eq := input_counts_equal xs two l lo hi
  have count := (ordered_dimensions p H two l lo hi).1
  change Fintype.card ((maskProduct xs two l lo hi).Input × (dilationProduct xs two).Input) = _ at count
  rw [Fintype.card_prod, ←eq, ←sq, mul_comm 2 H, pow_mul] at count
  have each := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp count
  exact ⟨each,eq.symm.trans each⟩

end Nonadditivity.DeterministicCatalogue
