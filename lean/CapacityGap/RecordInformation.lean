import CapacityGap.FourierRecord
noncomputable section
namespace Nonadditivity.FourierRecord
open QIT Entropy
open scoped Matrix NNReal
variable {D W : Type*} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
/-- Convert the exact Fourier ensemble's Holevo information in bits to the
natural-log entropy difference consumed by physical list recovery. -/
theorem information_nats (v : W → D → ℂ) (hv : ∑ w,mass (v w)=1) :
    (vectorEnsemble v hv).holevoInformation * Real.log 2 =
      (DensityMatrix.mixture (fun w => mass (v w)) (fun w => mass_nonneg (v w)) hv (fun w => ket (v w))).vonNeumann -
        ∑ w,mass (v w)*(ket (v w)).vonNeumann := by
  let μ := fun w => mass (v w)
  let β := DensityMatrix.mixture μ (fun w => mass_nonneg (v w)) hv (fun w => ket (v w))
  have hb : (vectorEnsemble v hv).averageState=FlagEntropy.toState β := by
    apply QIT.State.ext
    rw [QIT.Ensemble.averageState_matrix]
    change (∑ w, (⟨mass (v w),mass_nonneg _⟩:ℝ≥0) • (ket (v w)).matrix) = β.matrix
    rw [show β.matrix=∑ w, (μ w:ℂ) • (ket (v w)).matrix from rfl]
    apply Finset.sum_congr rfl
    intro w _
    rfl
  rw [QIT.Ensemble.holevoInformation_def,sub_mul,hb,FlagEntropy.toState_entropy,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  change μ w*(FlagEntropy.toState (ket (v w))).vonNeumann*Real.log 2=_
  rw [mul_assoc,FlagEntropy.toState_entropy]

end Nonadditivity.FourierRecord
