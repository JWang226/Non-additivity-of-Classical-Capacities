import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix ComplexOrder

/-- The exceptional fraction is fixed before the blocklength, input state, or real weight is chosen. -/
theorem Nonadditivity.Verification.simultaneousRadialEvent (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    let m := 2*k^2
    let V := Fin m → ZMod p
    let E := {e : Fin m × Fin m // e.1 < e.2}
    ∃ G : Finset (E → ZMod p),
      ((Gᶜ.card : ℝ) / Fintype.card (E → ZMod p) ≤ ((m+1 : ℕ) : ℝ) / (p : ℝ)^m) ∧
      ∀ J ∈ G, ∀ (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
        (W : V → Matrix d d ℂ)
        (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
        (hmul : ∀ v w, W v * W w =
          ZMod.stdAddChar ((∑ e, J e * (v e.val.1 * w e.val.2 - v e.val.2 * w e.val.1)) / 2) • W (v+w))
        (hadj : ∀ v, W (-v) = (W v)ᴴ)
        (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
        (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
        (ρ : Matrix (Fin n → d) (Fin n → d) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
        (∑ v : Fin n → V, (∏ j, z ^ (Finset.univ.filter (fun i => v j i ≠ 0)).card) *
          Complex.normSq (ρ * Matrix.of (fun (x y : Fin n → d) => ∏ j, W (v j) (x j) (y j))).trace) ≤
        Real.exp ((2 * Real.log p / k + ((p : ℝ)-1) / (m : ℝ)) * (m*n : ℕ)) *
          (1 + ((p : ℝ)-1)*z^2)^(k^2*n) := by
  sorry
