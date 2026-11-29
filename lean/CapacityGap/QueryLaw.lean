import CapacityGap.QueryAccounting
import CapacityGap.MeanAcceptance
import CapacityGap.MaskAffinity
import CapacityGap.ShortfallBudget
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

/-- An unconditional rejection bound on the actual enlarged-mask states. The same
old test is used in every enlargement of a completed core. -/
theorem physical (sys : System p m d) (ρ : DensityMatrix d) (C : Mask → Finset (Fin m))
    (l t θ ω k : ℝ) (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1) (hm : 0<m)
    (hw : 0≤ω) (hk : k=Real.exp (ω-θ))
    (P : Mask → Fin m → Matrix d d ℂ) (err : Mask → Mask → Fin m → ℝ)
    (old : Mask → Fin m → ℝ)
    (good : ∀ a : Row C, 0≤P a.1 a.2.2.val ∧ P a.1 a.2.2.val≤1)
    (hdata : ∀ a : Row C,
      let b := a.1
      let c := a.2.1
      let i := a.2.2.val
      let full := joinMask (bits (C b)) c
      let α := state sys ρ (Function.update full i true)
      let β := state sys ρ full
      old b i=1-(α.matrix*P b i).trace.re ∧
      k*(1-err b c i)=(P b i*CFC.sqrt β.matrix*P b i*CFC.sqrt β.matrix).trace.re) :
    let D := fun b c i => Affinity.relativeEntropy
      (state sys ρ (Function.update (joinMask (bits (C b)) c) i true)) (state sys ρ (joinMask (bits (C b)) c))
    average C l t err/(m:ℝ) ≤ ShortfallBudget.errorBound ω θ
      (average C l t (fun b c i => D b c i-θ)/(m:ℝ))
      ((1-t)*mean (fun b => ∑ i, if i∈C b then 0 else old b i) l/(m:ℝ)) := by
  intro D
  let f (a : Row C) := joinMask (bits (C a.1)) a.2.1
  let i (a : Row C) := a.2.2.val
  let a (q : Row C) := state sys ρ (Function.update (f q) (i q) true)
  let b (q : Row C) := state sys ρ (f q)
  have h := MeanAcceptance.physical_subprobability (weight C l t) (fun q => 1-err q.1 q.2.1 (i q))
    (fun q => old q.1 (i q)) (weight_pos C hl ht) (weight_sum C hl ht hm) θ ω k hk
    a b (fun q => P q.1 (i q)) (fun _ => (p:ℝ))
    (fun q => MaskAffinity.adjacent_domination sys.U (f q) (i q) ρ) good
    (fun q => (hdata q).1) (fun q => (hdata q).2)
  simp only [sub_sub_cancel] at h
  change (∑ q : Row C,weight C l t q*err q.1 q.2.1 q.2.2.val) ≤ _ at h
  rw [sum C l t err] at h
  have center := sum C l t (fun b c i => D b c i-θ)
  have oldsum := sum C l t (fun b _ i => old b i)
  rw [thinning] at oldsum
  change _ ≤ (1-Real.exp (-ω))*(∑ q : Row C,weight C l t q)+
    Real.exp (-ω)*(∑ q : Row C,weight C l t q*(D q.1 q.2.1 q.2.2.val-θ))+
    4*Real.exp (θ-ω)*Real.sqrt (∑ q : Row C,weight C l t q*old q.1 q.2.2.val) at h
  rw [center,oldsum] at h
  have mass := mul_le_mul_of_nonneg_left (weight_sum C hl ht hm)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)))
  dsimp only [ShortfallBudget.errorBound]
  linarith only [h,mass]

end Nonadditivity.QueryLaw
