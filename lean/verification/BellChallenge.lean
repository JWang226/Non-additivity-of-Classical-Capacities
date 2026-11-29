import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-- Expected logarithmic support deficit for the independently flagged Bell labels. -/
theorem Nonadditivity.Bell.flaggedRate {m p h : ℕ} [NeZero p] (hh : 0 < h)
    (retention : ℝ) (H : Fin m → Finset (ZMod p)) (hc : ∀ i, (H i).card = h) :
    (∑ b : Fin m → Bool, (∏ i, if b i then retention else 1 - retention) *
       (Real.log ((p : ℝ) ^ m) - Real.log ((Fintype.piFinset
         (fun i => if b i then H i else Finset.univ)).card : ℝ))) =
      (m : ℝ) * retention * Real.log ((p : ℝ) / h) := by
  sorry
