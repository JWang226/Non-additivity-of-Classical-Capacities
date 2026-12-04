import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace Nonadditivity.SMFiniteTilt

/-- Contribution of one omitted coordinate to the tilted purity, in bits. -/
def gain (p η c g : ℝ) : ℝ :=
  Real.logb 2 (1-η) + (g/p)*Real.logb 2 ((1-η+η*p*c)/(1-η))

end Nonadditivity.SMFiniteTilt
