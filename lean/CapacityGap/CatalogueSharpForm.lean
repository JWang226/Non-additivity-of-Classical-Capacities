import CapacityGap.DeterministicFrequency

/-! The radial norm threshold for a catalogue block. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open DeterministicFrequency
open scoped Matrix.Norms.L2Operator

def sharpNormThreshold (p b : ℕ) (α : ℝ) : ℝ :=
  (p:ℝ)^(4*Real.sqrt b) * (Real.sqrt (1+((p:ℝ)-1)*α^2))^b

end Nonadditivity.DeterministicCatalogue
