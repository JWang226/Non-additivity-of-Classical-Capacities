import CapacityGap.QueryAccounting
import CapacityGap.MeanAcceptance
import CapacityGap.MaskAffinity
import CapacityGap.MemoryBudget
/-! Joint Bernoulli law of the two masks and a uniformly sampled eligible row. -/
noncomputable section
namespace Nonadditivity.QueryLaw
open Finset PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy
open scoped MatrixOrder Matrix ComplexOrder
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mask" => Fin m → Bool

abbrev Row (C : Mask → Finset (Fin m)) :=
  (b : Mask) × (c : Mask) × {i : Fin m // joinMask (bits (C b)) c i=false}

def weight (C : Mask → Finset (Fin m)) (l t : ℝ) (a : Row C) :=
  (∏ i,bit l (a.1 i))*(∏ i,bit t (a.2.1 i))/(m:ℝ)

theorem sum (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Mask → Fin m → ℝ) :
    (∑ a : Row C,weight C l t a*f a.1 a.2.1 a.2.2.val) = average C l t f/(m:ℝ) := by
  have row (b c : Mask) : (∑ i : {i : Fin m // joinMask (bits (C b)) c i=false},f b c i.val) =
      ∑ i, if joinMask (bits (C b)) c i then 0 else f b c i := by
    rw [←Finset.sum_subtype (univ.filter (fun i => joinMask (bits (C b)) c i=false)) (by simp) (f b c),sum_filter]
    apply sum_congr rfl
    intro i _
    cases joinMask (bits (C b)) c i <;> simp
  simp only [Fintype.sum_sigma,weight,average,mean,Finset.sum_div,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have h := row b c
  let u := ∏ i,bit l (b i)
  let v := ∏ i,bit t (c i)
  change (∑ i : {i : Fin m // joinMask (bits (C b)) c i=false},u*v/(m:ℝ)*f b c i.val) = _
  rw [← Finset.mul_sum,h,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only [u,v]
  ring

theorem weight_pos (C : Mask → Finset (Fin m)) {l t : ℝ} (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1)
    (a : Row C) : 0≤weight C l t a := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg <;> apply prod_nonneg <;> intro j _
  · cases a.1 j <;> simp [bit,hl.1,sub_nonneg.mpr hl.2]
  · cases a.2.1 j <;> simp [bit,ht.1,sub_nonneg.mpr ht.2]

theorem weight_sum (C : Mask → Finset (Fin m)) {l t : ℝ} (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1)
    (hm : 0<m) : ∑ a : Row C,weight C l t a≤1 := by
  have h := sum C l t (fun _ _ _ => 1)
  simp only [mul_one] at h
  rw [h,div_le_one (Nat.cast_pos.mpr hm)]
  let ones : Mask → ℝ := fun _ => m
  have const (v : ℝ) : mean ones v=(m:ℝ) := by
    change (∑ b : Mask,(∏ i,bit v (b i))*(m:ℝ))=_
    rw [←sum_mul,MaskCounts.normalized,one_mul]
  apply le_trans (MemoryBudget.mean_le hl (g:=ones) _ ) (const l).le
  intro b
  apply le_trans (MemoryBudget.mean_le ht (g:=ones) _ ) (const t).le
  intro c
  calc
    _ ≤ ∑ _ : Fin m,(1:ℝ) := sum_le_sum fun i _ => by split <;> norm_num
    _ = _ := by simp [ones]

end Nonadditivity.QueryLaw
