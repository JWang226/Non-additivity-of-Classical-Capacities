import CapacityGap.DeterministicChannelsDilation
import CapacityGap.DeterministicEntropyGeometry

/-! Physical Weyl realization for a direct sum of different commutation forms. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open DeterministicEntropy.Geometry CoreTensor BlockCoordinates Finset
open scoped Matrix
variable {p n m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]
local notation "V" => Fin m → ZMod p

/-- Multiplication, adjoints, and traces of the tensor Weyl representation for
a block matrix with possibly different alternating blocks. -/
def manyRepresentation (B : Fin n → LinearMap.BilinForm (ZMod p) V)
    (X : ∀ j, Representation (B j) d) :
    Representation (DeterministicEntropy.Geometry.form B) (Fin n → d) where
  W v := Moment.blockTensor (fun j => (X j).W (blocks n m v j))
  zero := by simp only [map_zero, Pi.zero_apply, fun j => (X j).zero, tensor_one]
  mul v w := by
    rw [BlockWeyl.tensor_mul]
    simp_rw [fun j => (X j).mul]
    rw [tensor_scaled, character_sum, DeterministicEntropy.Geometry.form_apply,
      Finset.sum_div, map_add]
    rfl
  adjoint v := by
    rw [tensor_adjoint, map_neg]
    change Moment.blockTensor (fun j => (X j).W (-(blocks n m v j))) = _
    simp_rw [fun j => (X j).adjoint]
  trace v := by
    rw [tensor_trace]
    simp_rw [fun j => (X j).trace]
    by_cases he : v = 0
    · simp [he]
    · have h : ∃ j, blocks n m v j ≠ 0 := by
        by_contra! hh
        exact he ((blocks n m).injective ((funext hh).trans (map_zero _).symm))
      obtain ⟨j,hj⟩ := h
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem many_dual (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (y : Fin (n*m) → ZMod p) :
    blocks n m (DualMask.dual (DeterministicEntropy.Geometry.form B)
      (DeterministicEntropy.Geometry.nondegenerate B ha hn) y) =
      fun j => DualMask.dual (B j) (hn j) (blocks n m y j) := by
  let M := DeterministicEntropy.Geometry.form B
  let nondeg := DeterministicEntropy.Geometry.nondegenerate B ha hn
  let v := fun j => DualMask.dual (B j) (hn j) (blocks n m y j)
  suffices DualMask.dual M nondeg y = (blocks n m).symm v by
    rw [this, LinearEquiv.apply_symm_apply]
  apply (M.toDual nondeg).injective
  apply LinearMap.ext
  intro z
  change M (DualMask.dual M nondeg y) z = M ((blocks n m).symm v) z
  rw [DualMask.pairing, SprinklingChart.dot_blocks, DeterministicEntropy.Geometry.form_apply,
    LinearEquiv.apply_symm_apply]
  exact Finset.sum_congr rfl (fun j _ => (DualMask.pairing _ _ _ _).symm)

/-- The product representation's dual displacement is exactly the physical
tensor of the block displacements, including their phases. -/
theorem many_displacement_eq [Nonempty d]
    (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (X : ∀ j, Representation (B j) d)
    (y : Fin (n*m) → ZMod p) :
    (DualMask.displacement (DeterministicEntropy.Geometry.form B)
      (DeterministicEntropy.Geometry.alt B ha) (DeterministicEntropy.Geometry.nondegenerate B ha hn)
      (manyRepresentation B X) y : Matrix _ _ ℂ) =
      Moment.blockTensor (fun j => (DualMask.displacement (B j) (ha j) (hn j) (X j)
        (blocks n m y j) : Matrix d d ℂ)) := by
  change Moment.blockTensor _ = _
  dsimp only [manyRepresentation, DualMask.displacement]
  rw [map_neg, many_dual B ha hn]
  rfl

/-- The same physical system can be passed to the heterogeneous entropy trial
or directly to the tensor-product Kraus converse. Both its test basis and
its noise unitaries agree, including the dual noise coordinates. -/
theorem many_system_eq [Nonempty d]
    (B : Fin n → LinearMap.BilinForm (ZMod p) V) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) (X : ∀ j, Representation (B j) d)
    (two : (2:ZMod p) ≠ 0) (hd : Fintype.card V = Fintype.card d * Fintype.card d) :
    SprinklingChart.system (DeterministicEntropy.Geometry.form B) (DeterministicEntropy.Geometry.alt B ha)
      (DeterministicEntropy.Geometry.nondegenerate B ha hn) two (manyRepresentation B X)
      (cardinality n hd) =
    productSystem (fun j => SprinklingChart.system (B j) (ha j) (hn j) two (X j) hd) := by
  have same {S T : PhysicalSprinkling.System p (n*m) (Fin n → d)}
      (unitaries : S.U = T.U) (weyls : S.W = T.W) : S = T := by
    cases S; cases T; congr
  apply same
  rotate_left
  · rfl
  funext y
  apply Subtype.ext
  exact many_displacement_eq B ha hn X y

end Nonadditivity.DeterministicCatalogue
