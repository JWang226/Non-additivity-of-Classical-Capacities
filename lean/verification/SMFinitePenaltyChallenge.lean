import CapacityGap.Affinity

/-! Spectral filters and the finite translated-test penalty for singular physical states. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem tilted_trace (a b : DensityMatrix d) {K : ℝ} (dom : a.matrix ≤ K • b.matrix)
    (U : unitary (Mat d)) (g : d → ℝ) (hg : ∀ i, 0<g i)
    (positive : 0 < (spectral U g*root b*spectral U g*root b).trace.re) :
    Real.exp (2*(a.matrix*spectral U (fun i => Real.log (g i))).trace.re-relativeEntropy a b) ≤
      (spectral U g*root b*spectral U g*root b).trace.re := by
  sorry

theorem effect_shift_penalty {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) (L : Mat d) {K : ℝ}
    (dom : a.matrix ≤ K • b.matrix) (pos : 0 ≤ L) (con : L ≤ 1) (c : ℝ) (hc : 0<c) :
    Real.exp (-relativeEntropy a b-2*(1-(a.matrix*L).trace.re)*Real.log (1+c))-
      (1+2*c)/c^2 ≤ (L*CFC.sqrt b.matrix*L*CFC.sqrt b.matrix).trace.re := by
  sorry

end Nonadditivity.SMFiniteShift
