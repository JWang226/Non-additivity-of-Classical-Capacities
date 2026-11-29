import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Finset.Powerset

theorem Nonadditivity.Verification.listFourierCoefficient {p h : ℕ} [NeZero p]
    (hp : 1 < p) (hh : 0 < h) (hhp : h ≤ p) (a : ZMod p) (ha : a ≠ 0) :
    (∑ H ∈ (Finset.univ : Finset (ZMod p)).powersetCard h,
      Complex.normSq ((∑ y ∈ H, ZMod.stdAddChar (a*y)) / (h : ℂ))) / (p.choose h : ℝ) =
      ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ)-1)) := by
  sorry
