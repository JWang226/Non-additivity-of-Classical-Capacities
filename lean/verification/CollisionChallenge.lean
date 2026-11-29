import Nonadditivity.Channels
import Mathlib.Data.ZMod.Basic

open Nonadditivity.Channels
open scoped Matrix ComplexOrder
noncomputable section

/-- The same probability law represents all squared conditional collisions. -/
theorem Nonadditivity.Verification.commonCollisionLaw
    {d : Type*} [Fintype d] [DecidableEq d] {p m : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hU : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (X : Matrix d d ℂ) (hX : X.PosSemidef)
    (hbase : let b := (KrausChannel.uniformUnitary U).map X; (b*b).trace.re = 1) :
    ∃ μ : (Fin m → ZMod p) → ℝ, (∀ y, 0 ≤ μ y) ∧ (∑ y, μ y) = 1 ∧
      ∀ A : Finset (Fin m),
        let b := (KrausChannel.uniformUnitary (fun y : Fin m → ZMod p =>
          U (fun i => if decide (i ∈ A) then 0 else y i))).map X
        (b*b).trace.re = (p:ℝ)^A.card * ∑ y, if ∀ i ∈ A, y i = 0 then μ y else 0 := by
  sorry
