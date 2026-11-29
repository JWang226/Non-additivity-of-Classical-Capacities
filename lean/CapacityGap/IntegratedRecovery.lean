import CapacityGap.TrialBounds
import CapacityGap.QueryLaw

/-! Integrate the per-mask physical recovery bound. The bad-block penalty is
charged once per exceptional block and the error once per eligible row. -/
noncomputable section
namespace Nonadditivity.IntegratedRecovery
open MaskDerivative SprinkledMask PhysicalSprinkling TrialBounds RegularMasks QueryAccounting
variable {n m : ℕ}
local notation "N" => n*m
local notation "Mask" => Fin (n*m) → Bool

theorem joint_add {s : ℕ} (l t : ℝ) (f g : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => f b c+g b c) = joint l t f+joint l t g := by
  simp only [joint,mean,mul_add,Finset.sum_add_distrib]

theorem joint_scale {s : ℕ} (l t a : ℝ) (f : (Fin s → Bool) → (Fin s → Bool) → ℝ) :
    joint l t (fun b c => a*f b c)=a*joint l t f := by
  unfold joint
  simp_rw [mean_scale]

theorem joint_first {s : ℕ} (l t : ℝ) (f : (Fin s → Bool) → ℝ) :
    joint l t (fun b _ => f b)=mean f l := by
  unfold joint
  simp_rw [mean_const]

theorem joint_const {s : ℕ} (l t a : ℝ) :
    joint (m:=s) l t (fun _ _ => a)=a := by rw [joint_first,mean_const]

theorem integrate (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (l t L atom ao ω : ℝ)
    (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1) (hn : 0<n) (hm : 0<m)
    (err : Mask → Mask → Fin N → ℝ) (bad : Mask → Mask → ℝ)
    (room : ∀ b c,
      (f (joinMask (bits (C b)) c)-f (bits (C b)))/3 ≤
      ((C b).card*L-2*f (bits (C b))) +
      ((n:ℝ)*atom+(n:ℝ)*(ao*(m:ℝ))*(ω+Real.log 2)+
      49*(∑ i,if joinMask (bits (C b)) c i then 0 else err b c i) + bad b c*((m:ℝ)*L/3))) :
    gain C f l t/3 ≤ memory C f L l+
      (atom/(m:ℝ)+ao*(ω+Real.log 2)+49*(average C l t err/(N:ℕ))+
        (joint l t bad/(n:ℝ))*(L/3)) := by
  let F (b c : Mask) := f (joinMask (bits (C b)) c)-f (bits (C b))
  let M (b : Mask) := (C b).card*L-2*f (bits (C b))
  let E (b c : Mask) := ∑ i,if joinMask (bits (C b)) c i then 0 else err b c i
  let A : ℝ := (n:ℝ)*atom+(n:ℝ)*(ao*(m:ℝ))*(ω+Real.log 2)
  let B : ℝ := (m:ℝ)*L/3
  have point (b c : Mask) : (1/3:ℝ)*F b c ≤ M b+(A+49*E b c+B*bad b c) := by
    simpa only [F,M,E,A,B,one_div,←div_eq_inv_mul,mul_comm B] using room b c
  have integrated : joint l t (fun b c => (1/3:ℝ)*F b c) ≤ joint l t (fun b c => M b+(A+49*E b c+B*bad b c)) :=
    MemoryBudget.mean_le hl (fun b => MemoryBudget.mean_le ht (point b))
  rw [joint_scale,joint_add,joint_first,joint_add,joint_add,joint_const,joint_scale,joint_scale] at integrated
  change (1/3:ℝ)*joint l t F ≤ mean M l + (A+49*average C l t err+B*joint l t bad) at integrated
  have npos : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have mpos : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have Npos := mul_pos npos mpos
  change joint l t F/((n*m:ℕ):ℝ)/3 ≤ mean M l/((n*m:ℕ):ℝ)+_
  push_cast
  apply le_of_mul_le_mul_right _ Npos
  dsimp only [A,B] at integrated
  convert integrated using 1 <;> field_simp [npos.ne', mpos.ne']

end Nonadditivity.IntegratedRecovery
