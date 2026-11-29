import Nonadditivity.Entropy
import Nonadditivity.AdjointPurity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.Matrix.Order

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

theorem Nonadditivity.Verification.effectAffinity
    {d : Type*} [Fintype d] [DecidableEq d] (a b : DensityMatrix d) (P : Matrix d d ℂ)
    {K : ℝ} (hdom : a.matrix ≤ K • b.matrix) (hP : 0 ≤ P) (hP₁ : P ≤ 1) :
    let lg := fun (s : DensityMatrix d) => Unitary.conjStarAlgAut ℂ _ s.positive.isHermitian.eigenvectorUnitary
      (Matrix.diagonal fun i => ((Real.log (s.weights i) : ℝ) : ℂ))
    let D := (a.matrix * (lg a - lg b)).trace.re
    Real.exp (-D) - 4 * Real.sqrt (1 - (a.matrix * P).trace.re) ≤
      (P * CFC.sqrt b.matrix * P * CFC.sqrt b.matrix).trace.re := by
  sorry
