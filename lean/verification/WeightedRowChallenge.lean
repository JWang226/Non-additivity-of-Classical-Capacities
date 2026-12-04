import Nonadditivity.StateEnsembles
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
open Finset Nonadditivity Nonadditivity.Entropy
open scoped Classical Matrix MatrixOrder ComplexOrder

theorem Nonadditivity.SMRows.wide_word_information_bits
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 336 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : ∀ ν : Fin q → ZMod p → ℝ, (∀ i y, 0 ≤ ν i y) → (∀ i, ∑ y, ν i y = 1) →
      (univ.filter fun x => (2*(p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, ν i (f i x)).card ≤ B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.logb 2 H ≤ Real.logb 2 p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (0.424 : ℝ) * (shannon w / Real.log 2 - Real.logb 2 (1 + b * Real.logb 2 p) -
      Real.logb 2 (B : ℝ) - Real.logb 2 p) -
        ((b : ℝ)*Real.logb 2 ((p:ℝ)/H)/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann / Real.log 2 - ∑ x, w x * ((ρ x).vonNeumann / Real.log 2) := by
  sorry
