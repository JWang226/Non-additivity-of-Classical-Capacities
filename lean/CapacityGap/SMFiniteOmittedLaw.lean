import CapacityGap.Tilt

/-! Law of a mask and an omitted coordinate. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin

/-- Sampling a Bernoulli mask and a uniform coordinate, conditional on that
coordinate being omitted. Retained pairs have zero probability. -/
def omittedWeight {m : ℕ} (l : ℝ) (j : (Fin m → Bool) × Fin m) : ℝ :=
  (if j.1 j.2 then 0 else Tilt.maskMass l j.1) / ((m:ℝ)*(1-l))

end Nonadditivity.SMFiniteBin
