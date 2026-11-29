import CapacityGap.CommonForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix ComplexOrder Classical
noncomputable section

/-- One physical projective family of the exact dimension works for every
tensor power, input state, and radial weight. -/
theorem Nonadditivity.CommonForm.fixed_physical_radial (p k : ℕ) [Fact p.Prime] (hk : 0 < k)
    (hL : 2000 ≤ Real.log (p:ℝ)) :
    let m := 2*k^2
    let V := Fin m → ZMod p
    let E := {e : Fin m × Fin m // e.1 < e.2}
    ∃ (J : E → ZMod p) (R : Submodule (ZMod p) V) (W : V → Matrix R R ℂ),
      Fintype.card R = p^(m/2) ∧ W 0 = 1 ∧
      (∀ v w, W v * W w = ZMod.stdAddChar
        ((∑ e, J e * (v e.val.1 * w e.val.2 - v e.val.2 * w e.val.1)) / 2) • W (v+w)) ∧
      (∀ v, W (-v) = (W v)ᴴ) ∧
      (∀ v, (W v).trace = if v=0 then (Fintype.card R:ℂ) else 0) ∧
      ∀ (n : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 →
        ∀ ρ : Matrix (Fin n → R) (Fin n → R) ℂ, ρ.PosSemidef → ρ.trace = 1 →
          (∑ v : Fin n → V, (∏ j, z^(Finset.univ.filter (fun i => v j i ≠ 0)).card) *
            Complex.normSq (ρ * Matrix.of (fun (a b : Fin n → R) =>
              ∏ j, W (v j) (a j) (b j))).trace) ≤
            Real.exp ((2*Real.log p/k + ((p:ℝ)-1)/(m:ℝ))*(m*n:ℕ)) *
              (1+((p:ℝ)-1)*z^2)^(k^2*n) := by
  obtain ⟨J,R,W,_,hc,hz,hm,ha,ht,_,_,radial⟩ := fixed_chart p k hk hL
  exact ⟨J,R,W,hc,hz,hm,ha,ht,radial⟩
