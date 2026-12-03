import CapacityGap.QueryLaw

/-! Jensen's inequality for the true physical row effects. The eligible-row
law is a subprobability measure, so its missing mass is given zero centered
divergence and zero rejection before applying the probability-law estimate. -/
noncomputable section
namespace Nonadditivity.SMPhysicalRows
open Finset QueryAccounting PhysicalSprinkling SprinkledMask MaskDerivative Entropy
open scoped Matrix MatrixOrder ComplexOrder

def rejectionBound (θ center old : ℝ) := 1 - Real.exp (-center) + 4 * Real.exp θ * Real.sqrt old

private theorem jensen_rejection {I : Type*} [Fintype I]
    (w D δ acc : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i ≤ 1)
    (θ : ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (hit : ∀ i, Real.exp θ*(Real.exp (-D i)-4*Real.sqrt (δ i)) ≤ acc i) :
    (∑ i,w i*(1-acc i)) ≤ rejectionBound θ (∑ i,w i*(D i-θ)) (∑ i,w i*δ i) := by
  let w' := fun i : Option I => i.elim (1 - ∑ j,w j) w
  let D' := fun i : Option I => i.elim θ D
  let δ' := fun i : Option I => i.elim 0 δ
  let acc' := fun i : Option I => i.elim 1 acc
  have wp (i) : 0 ≤ w' i := by cases i <;> first | exact sub_nonneg.mpr hs | exact hw _
  have mass : ∑ i,w' i=1 := by simp [w',Fintype.sum_option]
  have dp (i) : 0 ≤ δ' i := by cases i <;> first | exact le_rfl | exact hδ _
  have good (i) : Real.exp θ*(Real.exp (-D' i)-4*Real.sqrt (δ' i)) ≤ acc' i := by
    cases i with
    | none => simp only [D',δ',acc',Option.elim_none,Real.sqrt_zero,mul_zero,sub_zero,
        Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne',le_refl]
    | some i => exact hit i
  have h := MeanAcceptance.rejection w' D' δ' acc' wp mass (Real.exp θ) (Real.exp_pos _).le dp good
  simp only [Fintype.sum_option,w',D',δ',acc',Option.elim_none,Option.elim_some,sub_self,
    mul_zero,zero_add] at h
  have centered : (1-∑ i,w i)*θ + ∑ i,w i*D i = θ + ∑ i,w i*(D i-θ) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]
    ring
  unfold rejectionBound
  rw [centered,neg_add,Real.exp_add,←mul_assoc,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul] at h
  exact h

/-- Sprinkling keeps the old test independent of the bits determining row
eligibility. Its mean rejection tends to zero even after completing the mask. -/
theorem physical_jensen {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (S : System p m d) (ρ : DensityMatrix d) (C : (Fin m → Bool) → Finset (Fin m))
    (l t θ k : ℝ) (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1) (hm : 0<m)
    (hk : k=Real.exp (-θ))
    (P : (Fin m → Bool) → Fin m → Matrix d d ℂ)
    (err : (Fin m → Bool) → (Fin m → Bool) → Fin m → ℝ)
    (old : (Fin m → Bool) → Fin m → ℝ)
    (hP : ∀ a : QueryLaw.Row C, 0≤P a.1 a.2.2.val ∧ P a.1 a.2.2.val≤1)
    (hdata : ∀ a : QueryLaw.Row C,
      let b := a.1
      let c := a.2.1
      let i := a.2.2.val
      let mask := joinMask (bits (C b)) c
      let α := state S ρ (Function.update mask i true)
      let β := state S ρ mask
      old b i=1-(α.matrix*P b i).trace.re ∧
      k*(1-err b c i)=(P b i*CFC.sqrt β.matrix*P b i*CFC.sqrt β.matrix).trace.re) :
    let D := fun b c i => Affinity.relativeEntropy
      (state S ρ (Function.update (joinMask (bits (C b)) c) i true)) (state S ρ (joinMask (bits (C b)) c))
    average C l t err/(m:ℝ) ≤ rejectionBound θ
      (average C l t (fun b c i => D b c i-θ)/(m:ℝ))
      ((1-t)*mean (fun b => ∑ i,if i∈C b then 0 else old b i) l/(m:ℝ)) := by
  intro D
  let I := QueryLaw.Row C
  let w := QueryLaw.weight C l t
  let idx (a : I) := a.2.2.val
  let mask (a : I) := joinMask (bits (C a.1)) a.2.1
  let α (a : I) := state S ρ (Function.update (mask a) (idx a) true)
  let β (a : I) := state S ρ (mask a)
  let δ (a : I) := old a.1 (idx a)
  let acc (a : I) := 1-err a.1 a.2.1 (idx a)
  have δnonneg (a : I) : 0 ≤ δ a := by
    have h := Affinity.trace_mono _ (α a).positive (hP a).2
    rw [show δ a = 1-((α a).matrix*P a.1 (idx a)).trace.re from (hdata a).1]
    simpa only [Matrix.mul_one,(α a).normalized,Complex.one_re,sub_nonneg] using h
  have link (a : I) : Real.exp θ*(Real.exp (-D a.1 a.2.1 (idx a))-4*Real.sqrt (δ a)) ≤ acc a := by
    have h := Affinity.effect_affinity (α a) (β a) (P a.1 (idx a))
      (MaskAffinity.adjacent_domination S.U (mask a) (idx a) ρ) (hP a).1 (hP a).2
    rw [←(hdata a).1,←(hdata a).2] at h
    have scaled := mul_le_mul_of_nonneg_left h (Real.exp_pos θ).le
    have cancel : Real.exp θ * k = 1 := by rw [hk,Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne']
    rw [←mul_assoc,cancel,one_mul] at scaled
    exact scaled
  have h := jensen_rejection w (fun a => D a.1 a.2.1 (idx a)) δ acc
    (QueryLaw.weight_pos C hl ht) (QueryLaw.weight_sum C hl ht hm) θ δnonneg link
  simp only [acc,sub_sub_cancel,idx] at h
  have oldSum := QueryLaw.sum C l t (fun b _ i => old b i)
  rw [thinning] at oldSum
  change (∑ a : QueryLaw.Row C, QueryLaw.weight C l t a * err a.1 a.2.1 a.2.2.val) ≤
    rejectionBound θ (∑ a : QueryLaw.Row C, QueryLaw.weight C l t a * (D a.1 a.2.1 a.2.2.val-θ))
      (∑ a : QueryLaw.Row C, QueryLaw.weight C l t a * old a.1 a.2.2.val) at h
  rw [QueryLaw.sum C l t err,QueryLaw.sum C l t (fun b c i => D b c i-θ),oldSum] at h
  exact h

end Nonadditivity.SMPhysicalRows
