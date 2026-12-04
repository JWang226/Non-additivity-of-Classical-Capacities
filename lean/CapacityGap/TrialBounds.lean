import CapacityGap.RegularMasks

/-! Normalized entropy gain and memory for a completed mask and its independent restoration. -/
noncomputable section
namespace Nonadditivity.TrialBounds
open PhysicalSprinkling SprinkledMask MaskDerivative RegularMasks Finset
open scoped Classical
variable {N : ℕ}
local notation "Mask" => Fin N → Bool

theorem mean_const (l a : ℝ) : mean (fun _ : Mask => a) l = a := by
  change (∑ b : Mask,(∏ i,bit l (b i))*a)=a
  rw [←sum_mul,MaskCounts.normalized,one_mul]

theorem mean_scale (l a : ℝ) (f : Mask → ℝ) : mean (fun b => a*f b) l=a*mean f l := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem mean_zero (f : Mask → ℝ) : mean f 0=f (fun _ => false) := by
  unfold mean
  rw [sum_eq_single (fun _ => false)]
  · simp [bit]
  · intro b _ hb
    obtain ⟨i,h⟩ := Function.ne_iff.mp hb
    have h' : b i=true := Bool.eq_true_of_not_eq_false h
    rw [prod_eq_zero (mem_univ i) (by simp [h',bit]),zero_mul]
  · simp

theorem gain_eq (f : Mask → ℝ) (C : Mask → Finset (Fin N)) (l t : ℝ) :
    joint l t (fun b c => f (joinMask (bits (C b)) c)-f (bits (C b))) =
      sprinkled f (fun b => bits (C b)) l t-sprinkled f (fun b => bits (C b)) l 0 := by
  have off (b : Mask) : mean (fun c => f (joinMask (bits (C b)) c)) 0=f (bits (C b)) := by
    rw [mean_zero]
    congr 1
    funext i
    simp [joinMask]
  have sub (v : ℝ) (a b : Mask → ℝ) : mean (fun i => a i-b i) v=mean a v-mean b v := by
    simp only [mean,mul_sub,Finset.sum_sub_distrib]
  unfold joint sprinkled
  simp_rw [off]
  simp_rw [sub,mean_const]

def gain (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (l t : ℝ) :=
  joint l t (fun b c => f (joinMask (bits (C b)) c)-f (bits (C b)))/(N:ℝ)
def memory (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (L l : ℝ) :=
  mean (fun b => (C b).card*L-2*f (bits (C b))) l/(N:ℝ)

end Nonadditivity.TrialBounds
