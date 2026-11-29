import Nonadditivity.Channels
open Nonadditivity.Entropy Nonadditivity.Channels
open scoped Matrix
noncomputable section

/-- A two-coordinate entropy inequality for arbitrary finite-dimensional inputs. -/
theorem Nonadditivity.Verification.twirlEntropy
    {d I J : Type*} [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (U : I → unitary (Matrix d d ℂ)) (V : J → unitary (Matrix d d ℂ))
    (hc : ∀ i j (ρ : DensityMatrix d), (ρ.unitaryConjugate (U i)).unitaryConjugate (V j) =
       (ρ.unitaryConjugate (V j)).unitaryConjugate (U i))
    (ρ : DensityMatrix d) :
    let A := (KrausChannel.uniformUnitary U).output
    let B := (KrausChannel.uniformUnitary V).output
    ρ.vonNeumann + (A (B ρ)).vonNeumann ≤ (A ρ).vonNeumann + (B ρ).vonNeumann := by
  sorry
