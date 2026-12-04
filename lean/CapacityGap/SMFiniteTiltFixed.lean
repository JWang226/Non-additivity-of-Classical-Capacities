import CapacityGap.SMFiniteTiltDefs
import CapacityGap.NonadditiveSingleWeight

/-! The fixed-mask gain statement used by the finite tilt. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- The gain in bits at the fixed mask, before averaging over masks. -/
def FixedMaskGain {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Mat d)) (ρ : DensityMatrix d)
    (T : Fin m → Bool) {r : ℕ} (e : Fin r ≃ {i : Fin m // i ∉ trueSites T}) (J η : ℝ) : Prop :=
  (Real.log (Fintype.card d) - (coreState U ρ (trueSites T)).vonNeumann)/Real.log 2 +
    ∑ j, gain p η J⁻¹
      (collision (coreState U ρ (insert (e j).val (trueSites T))) (coreState U ρ (trueSites T))) ≤
    Real.logb 2 (exteriorMoment U ρ (trueSites T) e (Fintype.card d) J η)

end Nonadditivity.SMFiniteTilt
