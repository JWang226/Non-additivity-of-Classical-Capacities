import CapacityGap.DeterministicEntropyPhysical

/-! Regular query blocks for the weighted row law. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset LocalChart SchurRectangle
open scoped Classical

/-- Blocks with at least 0.47m queried coordinates and at most 0.501tm restored coordinates. -/
def currentRegularBlocks {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
    (t : ℝ) (b c : Fin (n*m) → Bool) : Finset (Fin n) :=
  univ.filter fun j => 0.47*(m:ℝ) ≤ q A b c j ∧
    ((positions (color A b c j) 1).card:ℝ) ≤ 0.501*t*m

end Nonadditivity.DeterministicEntropy.Physical
