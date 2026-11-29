import Nonadditivity.Channels
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ZMod.Basic

open Nonadditivity.Entropy Nonadditivity.Channels
open scoped Matrix MatrixOrder
noncomputable section

theorem Nonadditivity.Verification.adjacentDomination
    {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    let out := fun (a : Fin m → Bool) => (KrausChannel.uniformUnitary (fun y : Fin m → ZMod p =>
      U (fun j => if a j then 0 else y j))).output ρ
    (out (Function.update b i true)).matrix ≤ (p : ℝ) • (out b).matrix := by
  sorry
