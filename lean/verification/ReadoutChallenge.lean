import Nonadditivity.QuantumHolevo
import Nonadditivity.EntropyProducts

open Nonadditivity.Entropy Nonadditivity.Channels
open scoped Matrix

theorem Nonadditivity.Verification.flaggedReadout
    {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]
    (T : KrausChannel d (F × G) K) (input : G → DensityMatrix d)
    (U : unitary (Matrix (F × G) (F × G) ℂ)) (q : F → ℝ) (noise : F → G → ℝ)
    (hq : ∑ f, q f = 1) (hn : ∀ f, ∑ y, noise f y = 1)
    (hout : ∀ a, (T.output (input a)).matrix =
      (U : Matrix _ _ ℂ) * Matrix.diagonal (fun x : F × G =>
        ((q x.1 * noise x.1 (x.2-a) : ℝ) : ℂ)) * (star U : Matrix _ _ ℂ)) :
    Real.log (Fintype.card G) - ∑ f, q f * shannon (noise f) ≤ T.holevo := by
  sorry
