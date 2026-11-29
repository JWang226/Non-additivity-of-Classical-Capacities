import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.Trace

/-- Mean of the explicitly normalized even trace moment for the twisted regular shifts. -/
theorem Nonadditivity.Verification.meanRegularTrace {p : ℕ} [Fact p.Prime]
    (m b : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let V := Fin m → ZMod p
    let E := {e : Fin m × Fin m // e.1 < e.2}
    let B (J : E → ZMod p) : Matrix V V ℂ :=
      ∑ v : V, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
        Matrix.of (fun x y : V => if x = v + y then
          ZMod.stdAddChar (∑ e, J e * (v e.val.1 * y e.val.2 - v e.val.2 * y e.val.1)) else 0)
    ((∑ J : E → ZMod p, ((B J) ^ (2*b)).trace / (Fintype.card V : ℂ)) /
      (Fintype.card (E → ZMod p) : ℂ)).re ≤
      (p : ℝ) ^ ((2*b)*(2*b)) * (1 + ((p : ℝ) - 1) * z^2) ^ (b*m) := by
  sorry
