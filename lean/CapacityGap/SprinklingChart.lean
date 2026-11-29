import CapacityGap.DualMask
import CapacityGap.BlockCoordinates
import CapacityGap.PhysicalSprinkling

/-! The physical sprinkling interface for a single chart and all of its tensor powers. -/
noncomputable section
namespace Nonadditivity.SprinklingChart
open CoreTensor DualMask BlockCoordinates
open scoped Classical Matrix
variable {p m : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (h₂ : (2:ZMod p)≠0) (X : Representation B d)
    (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d)

/-- The fixed symplectic representation supplies the channel's physical displacements. -/
def system : PhysicalSprinkling.System p m d where
  U := displacement B ha hn X
  W := X.W
  card := by simpa only [pow_two] using hd
  orth v w := by simpa only [eq_comm] using WeylBasis.orthogonal B X.W ha X.mul X.adjoint X.trace v w
  conj := conjugation B ha hn h₂ X
  mul y z := by
    let e := dual B hn
    refine ⟨ZMod.stdAddChar (B (-e y) (-e z)/2),?_,?_⟩
    · simp [ZMod.stdAddChar_apply,Complex.normSq_eq_norm_sq]
    · change X.W (-e y)*X.W (-e z)=_ • X.W (-e (y+z))
      simpa only [map_add,neg_add] using X.mul (-e y) (-e z)

/-- At every length the physical matrices come from the same input system. -/
def block (n : ℕ) : PhysicalSprinkling.System p (n*m) (Fin n → d) :=
  system (form n B) (alt n B ha) (nondegenerate n B ha hn) h₂ (representation n B X) (cardinality n hd)

theorem dot_blocks (n : ℕ) (y v : Fin (n*m) → ZMod p) :
    ∑ k, y k*v k = ∑ i, ∑ j, blocks n m y i j * blocks n m v i j := by
  calc
    _ = ∑ k : Fin n × Fin m, y (finProdFinEquiv k) * v (finProdFinEquiv k) :=
      (finProdFinEquiv.sum_comp (fun k => y k*v k)).symm
    _ = _ := Fintype.sum_prod_type _

theorem dual_blocks (n : ℕ) (y : Fin (n*m) → ZMod p) :
    blocks n m (dual (form n B) (nondegenerate n B ha hn) y) = fun i => dual B hn (blocks n m y i) := by
  apply ((BlockWeyl.form n B).toDual (BlockWeyl.nondegenerate n B ha hn)).injective
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := (blocks (p:=p) n m).surjective z
  change form n B (dual (form n B) (nondegenerate n B ha hn) y) v =
    BlockWeyl.form n B (fun i => dual B hn (blocks n m y i)) (blocks n m v)
  rw [pairing,dot_blocks,BlockWeyl.form_apply]
  simp_rw [pairing]

omit [Nonempty d] in
theorem displacement_blocks (n : ℕ) (y : Fin (n*m) → ZMod p) :
    ((block B ha hn h₂ X hd n).U y : Matrix _ _ ℂ) =
      Moment.blockTensor (fun i => ((system B ha hn h₂ X hd).U (blocks n m y i) : Matrix d d ℂ)) := by
  change (representation n B X).W (-dual (form n B) (nondegenerate n B ha hn) y) = _
  rw [physical,map_neg,dual_blocks B ha hn n y]
  rfl

end Nonadditivity.SprinklingChart
