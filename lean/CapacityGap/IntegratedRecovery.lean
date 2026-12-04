import CapacityGap.RegularMasks

/-! Linearity and normalization of the joint mask and restoration law. -/
noncomputable section
namespace Nonadditivity.IntegratedRecovery
open MaskDerivative RegularMasks

theorem joint_add {s : ℕ} (l t : ℝ) (f g : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => f b c+g b c) = joint l t f+joint l t g := by
  simp only [joint,mean,mul_add,Finset.sum_add_distrib]

theorem joint_scale {s : ℕ} (l t a : ℝ) (f : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => a*f b c)=a*joint l t f := by
  have scale {k : ℕ} (g : (Fin k → Bool) → ℝ) (v : ℝ) :
      mean (fun b => a*g b) v = a*mean g v := by
    simp only [mean,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  simp only [joint,scale]

theorem joint_first {s : ℕ} (l t : ℝ) (f : (Fin s → Bool) → ℝ) :
    joint l t (fun b _ => f b)=mean f l := by
  simp only [joint,mean,← Finset.sum_mul,MaskCounts.normalized,one_mul]

theorem joint_const {s : ℕ} (l t a : ℝ) :
    joint (m:=s) l t (fun _ _ => a)=a := by
  rw [joint_first]
  simp only [mean,← Finset.sum_mul,MaskCounts.normalized,one_mul]

end Nonadditivity.IntegratedRecovery
