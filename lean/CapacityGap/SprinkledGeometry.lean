import CapacityGap.ColorGeometry
import CapacityGap.LocalChart
import CapacityGap.BlockCompletion

/-! The completed and enlarged physical masks and the actual repeated-form Schur queries. -/
noncomputable section
namespace Nonadditivity.SprinkledGeometry
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p g n : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)
local notation "m" => (2*g^2)
local notation "Mask" => Fin (n*m) → Bool

def coreMask (b : Mask) : Mask := bits (LocalChart.complete A.C b)
def localMask (b : Mask) (j : Fin n) := bits (A.C (sectionMask b j))
def color (b c : Mask) (j : Fin n) := RegularMasks.color (localMask A b j) (sectionMask c j)
abbrev idx (b c : Mask) (t : Fin 4) (j : Fin n) := coords (color A b c j) t

theorem core_at (b : Mask) (j : Fin n) (i : Fin m) :
    coreMask A b (finProdFinEquiv (j,i))=localMask A b j i := by
  simp [coreMask,localMask,bits,LocalChart.complete_mem]

theorem core_eq (b c : Mask) :
    DualMask.retained (p:=p) (coreMask A b) = BlockSchur.coreSpace (idx A b c 0) := by
  have he : coreMask A b=join (localMask A b) := by
    funext k
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    rw [core_at]; change _=localMask A b (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1 _
    rw [Equiv.symm_apply_apply]
  rw [he,BlockGeometry.retained]
  congr 1
  funext j
  exact ColorGeometry.retained_core (localMask A b j) (sectionMask c j)

theorem local_core (b c : Mask) (j : Fin n) :
    CoreCompletion.radical (BlockSchur.oneForm A.J) (SchurProjection.coreSpan (idx A b c 0 j)) = ⊥ := by
  change CoreCompletion.radical (BlockSchur.oneForm A.J) (SchurProjection.coreSpan (K:=ZMod p) (coords (RegularMasks.color (localMask A b j) (sectionMask c j)) 0))=⊥
  rw [ColorGeometry.span,ColorGeometry.core_positions,show sites (localMask A b j)=_ from sites_bits _]
  exact A.core_regular _

theorem completed (b c : Mask) :
    CoreCompletion.radical (BlockSchur.manyForm (n:=n) A.J) (BlockSchur.coreSpace (idx A b c 0))=⊥ :=
  BlockGeometry.completed _ _ (local_core A b c)

theorem invertible (b c : Mask) (j : Fin n) :
    IsUnit ((ChartCore.matrix A.J).submatrix (idx A b c 0 j) (idx A b c 0 j)).det :=
  SchurProjection.minor_isUnit A.J _ A.two_ne_zero (local_core A b c j)

theorem disjoint (b c : Mask) (j : Fin n) (k t) : idx A b c 0 j k≠idx A b c 1 j t :=
  away _ (by decide : (0:Fin 4)≠1) _ _

/-- Every enlarged physical mask equals the completed core plus the retained tuple of words. -/
theorem enlarged (b c : Mask) :
    DualMask.retained (p:=p) (SprinkledMask.joinMask (coreMask A b) c) =
    CoreMaskTwirl.total (BlockSchur.manyForm (n:=n) A.J) (BlockSchur.coreSpace (idx A b c 0))
      (BlockSchur.support A.J (idx A b c 0) (idx A b c 1)) := by
  let z (j : Fin n) := SprinkledMask.joinMask (localMask A b j) (sectionMask c j)
  have he : SprinkledMask.joinMask (coreMask A b) c = join z := by
    funext k
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    change (coreMask A b (finProdFinEquiv (j,i)) || c (finProdFinEquiv (j,i))) =
      z (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1 _
    rw [core_at,Equiv.symm_apply_apply]
    rfl
  rw [he]
  exact BlockSchur.retained A.J _ _ (invertible A b c) z (fun j => enlarged_positions _ _)

abbrev words (b c : Mask) := BlockSchur.words A.J (idx A b c 0) (idx A b c 1) (disjoint A b c) (invertible A b c)
abbrev query (b c : Mask) (j : Fin n) (i) := BlockSchur.query A.J (idx A b c 0) (invertible A b c) j (idx A b c 2 j i)

/-- The one-block query of the selected finite chart acts on its own word by exactly
the rectangle used in the list event, even on entangled many-block inputs. -/
theorem test (b c : Mask) (j : Fin n) (i) (x : ∀ j,Fin (SchurRectangle.positions (color A b c j) 1).card → ZMod p) :
    let B := BlockSchur.manyForm (n:=n) A.J
    let Y := SchurRectangle.scheme (ZMod p) (color A b c j)
    (B.restrict (B.orthogonal (BlockSchur.coreSpace (idx A b c 0)))) (query A b c j i) (words A b c x).val =
      (ListRecovery.correctedRectangle Y.row Y.col Y.disjoint Y.correction A.J).toLin' (x j) i := by
  dsimp only
  rw [ColorGeometry.corrected]
  exact BlockSchur.test A.J _ _ (disjoint A b c) (invertible A b c) j _ i x

theorem fresh (b c : Mask) (j : Fin n) (i) :
    query A b c j i ∉ BlockSchur.support A.J (idx A b c 0) (idx A b c 1) :=
  BlockSchur.fresh A.J _ _ (invertible A b c) _ _ (away _ (by decide : (2:Fin 4)≠0) i) (away _ (by decide : (2:Fin 4)≠1) i)

end Nonadditivity.SprinkledGeometry
