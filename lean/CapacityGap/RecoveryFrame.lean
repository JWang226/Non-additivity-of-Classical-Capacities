import CapacityGap.ColorGeometry
import CapacityGap.LocalChart

/-! Data used by Schur recovery on one prescribed form. The dimension,
physical input basis and fixed bound on the list of possible words are
independent of the number of channel uses. -/

noncomputable section
namespace Nonadditivity.LocalChart

open Finset CoreTensor ColorGeometry SchurRectangle
open scoped Classical

structure RecoveryFrame (p m : ℕ) [Fact p.Prime] where
  J : RandomForm.UpperPairs (Fin m) → ZMod p
  R : Type
  [finite : Fintype R]
  [decEq : DecidableEq R]
  [nonempty : Nonempty R]
  two_ne_zero : (2 : ZMod p) ≠ 0
  regular_form : (ChartCore.matrix J).toBilin'.Nondegenerate
  physical : Representation (ChartCore.matrix J).toBilin' R
  cardinality : Fintype.card (Fin m → ZMod p) = Fintype.card R * Fintype.card R
  C : (Fin m → Bool) → Finset (Fin m)
  contains : ∀ b, Collision.trueSites b ⊆ C b
  core_regular : ∀ b, CoreCompletion.radical (ChartCore.matrix J).toBilin'
    (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) (C b)) = ⊥
  wordCount : ℕ
  wordCount_pos : 0 < wordCount
  lists : ∀ a ∈ regular p m, ∀ Z : Fin (positions a 2).card → Finset (ZMod p),
    (∀ i, (Z i).card ≤ ⌈(p : ℝ)^((7 : ℝ)/8)⌉₊) →
    (univ.filter fun x : Fin (positions a 1).card → ZMod p =>
      (schur (coords a 2) (coords a 1) (coords a 0) J).toLin' x ∈
        ListRecovery.agreeing Z (scheme (ZMod p) a).threshold).card ≤ wordCount

attribute [instance] RecoveryFrame.finite RecoveryFrame.decEq RecoveryFrame.nonempty

variable {p m g : ℕ} [Fact p.Prime]

abbrev RecoveryFrame.system (F : RecoveryFrame p m) (n : ℕ) :=
  SprinklingChart.block (ChartCore.matrix F.J).toBilin'
    (ChartCore.matrix_isAlt F.J F.two_ne_zero) F.regular_form F.two_ne_zero
    F.physical F.cardinality n

/-- The original square charts supply all the data for dimension-independent recovery. -/
def Chart.recoveryFrame (A : Chart p g) : RecoveryFrame p (2*g^2) where
  J := A.J
  R := A.R
  two_ne_zero := A.two_ne_zero
  regular_form := A.regular_form
  physical := A.physical
  cardinality := A.cardinality
  C := A.C
  contains := A.contains
  core_regular := A.core_regular
  wordCount := p^⌈300*(p : ℝ)/Real.log (p : ℝ)⌉₊
  wordCount_pos := pow_pos (Fact.out : p.Prime).pos _
  lists := fun a ha Z hZ => ColorGeometry.lists a A.J _ _ (A.lists a ha) Z hZ

end Nonadditivity.LocalChart
