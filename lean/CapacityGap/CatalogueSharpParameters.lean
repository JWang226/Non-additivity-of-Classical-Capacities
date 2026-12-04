import CapacityGap.DeterministicCatalogueLayout
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Starting widths and entropy shortfall in Supplemental Theorem S16. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Shortfall s_p in bits per good coordinate. -/
def sharpShortfall (p : ℕ) : ℝ := (Real.sqrt p * (10^6*Real.log p)^8)⁻¹

/-- Half the least even width at least (128 ln(p)/s_p)². -/
def sharpHalfWidth (p : ℕ) : ℕ := ⌈(128*Real.log p/sharpShortfall p)^2/2⌉₊

def sharpThresholdSize (p : ℕ) : ℕ := (period p (sharpHalfWidth p))^2

/-- The simpler sufficient cutoff stated in the Letter. -/
def letterThresholdSize (p : ℕ) : ℕ := (period p ((p^2+1)/2))^2

end Nonadditivity.DeterministicCatalogue
