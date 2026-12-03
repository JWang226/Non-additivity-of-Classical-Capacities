import Mathlib.Analysis.SpecialFunctions.Log.Base
import Nonadditivity.EntropyMixtures
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic

open Finset Nonadditivity.Entropy
open scoped Classical Matrix MatrixOrder ComplexOrder

theorem Nonadditivity.SMRows.word_information_manuscript_bits
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 10^8 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : ∀ D : Fin q → Finset (ZMod p),
      (∀ i, (D i).card ≤ ⌈(p : ℝ)^((9 : ℝ)/10)⌉₊) →
      (univ.filter fun x : Fin b → ZMod p =>
        (7 : ℝ)/100*q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ)).card ≤ B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.logb 2 H ≤ Real.logb 2 p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (32 : ℝ)/100 * (shannon w / Real.log 2 - Real.logb 2 (4*(1 + b * Real.logb 2 p)) -
      Real.logb 2 (B : ℝ) - Real.logb 2 p) -
        ((b : ℝ)*Real.logb 2 p/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann / Real.log 2 - ∑ x, w x * ((ρ x).vonNeumann / Real.log 2) := by
  sorry
