import CapacityGap.DeterministicEntropyPhysical
import CapacityGap.SMPhysicalRowsTrial

/-! Averaging the same Fourier ensemble over flags with different physical
cores in different blocks. Entropy and collision estimates here use the
native natural-log convention of the physical matrix interface. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling SprinkledMask TrialBounds QueryAccounting RegularMasks
open MaskDerivative Finset BlockCoordinates BlockGeometry SMPhysicalRows
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool

def completion (b : Mask) := sites (coreMask A b)
theorem completion_bits (b : Mask) : bits (completion A b)=coreMask A b := bits_sites _

theorem contains (b : Mask) : sites b ⊆ completion A b := by
  intro i hi
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h := (A j).contains (sectionMask b j) (a:=i)
  have hit := h (by simpa only [Collision.trueSites,sectionMask,sites,mem_filter,mem_univ,true_and] using hi)
  simpa only [completion,sites,mem_filter,mem_univ,true_and,core_at,localMask,bits,
    decide_eq_true_eq] using hit

theorem completion_card (b : Mask) :
    (completion A b).card = ∑ j, ((A j).C (sectionMask b j)).card := by
  unfold completion sites
  rw [count_blocks]
  simp only [core_at,localMask,bits,decide_eq_true_eq, filter_mem_eq_inter, univ_inter]

theorem completion_mean (l : ℝ) :
    mean (NonadditiveMeanCore.added (completion A)) l =
      ∑ j, mean (NonadditiveMeanCore.added (A j).C) l := by
  have point (b : Mask) : NonadditiveMeanCore.added (completion A) b =
      ∑ j, NonadditiveMeanCore.added (A j).C (sectionMask b j) := by
    have card : (Collision.trueSites b).card = ∑ j, (Collision.trueSites (sectionMask b j)).card :=
      count_blocks (fun i => b i=true)
    unfold NonadditiveMeanCore.added
    have inc : Collision.trueSites b ⊆ completion A b := contains A b
    rw [Nat.cast_sub (card_le_card inc), completion_card, card]
    simp_rw [Nat.cast_sub (card_le_card ((A _).contains _))]
    push_cast
    rw [sum_sub_distrib]
  have commute (f : Fin n → Mask → ℝ) :
      mean (fun b => ∑ j, f j b) l = ∑ j, mean (f j) l := by
    simp only [mean, mul_sum]
    rw [sum_comm]
  rw [show NonadditiveMeanCore.added (completion A) =
      (fun b => ∑ j, NonadditiveMeanCore.added (A j).C (sectionMask b j)) from funext point, commute]
  exact sum_congr rfl (fun j _ => BlockAveraging.marginal _ j l)

theorem sum_rows (b c : Mask) (h : Fin (n*m) → ℝ) :
    (∑ j, ∑ i : Fin (q A b c j), h (rowIndex A b c j i)) =
      ∑ k, if joinMask (coreMask A b) c k then 0 else h k := by
  let T (k : Fin (n*m)) := if joinMask (coreMask A b) c k then 0 else h k
  change _=∑ k, T k
  rw [←finProdFinEquiv.sum_comp T,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [show (∑ i : Fin (q A b c j), h (rowIndex A b c j i)) =
    ∑ i, if color A b c j i=2 then h (finProdFinEquiv (j,i)) else 0 from
      SprinkledRecovery.row_sum (color A b c j) (fun i => h (finProdFinEquiv (j,i)))]
  apply sum_congr rfl
  intro i _
  simp only [T,joinMask,core_at,color,RegularMasks.color,sectionMask]
  by_cases h₁ : localMask A b j i=true <;> by_cases h₂ : c (finProdFinEquiv (j,i))=true <;> simp [h₁,h₂]

abbrev Assignment := (b c : Mask) → Physical.Record A b c

namespace Assignment
variable {A} (R : Assignment A)
def wordRate (l t : ℝ) := joint l t (fun b c => Entropy.shannon (R b c).prob) / ((n*m:ℕ):ℝ)
def infoRate (l t : ℝ) := joint l t (fun b c => (R b c).information) / ((n*m:ℕ):ℝ)
def errorRate (l t : ℝ) := joint l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / ((n*m:ℕ):ℝ)
def Packed (k : ℝ) : Prop := ∀ b c,
  (∀ j i y, 0 ≤ (R b c).effect j i y ∧ (R b c).effect j i y ≤ 1) ∧
  (∀ j i, ∑ y, (R b c).effect j i y ≤ k • 1)
end Assignment

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
abbrev system := SprinklingChart.system (F A) (alternating A) (nonsingular A) h₂ Y hd

set_option maxHeartbeats 1500000 in
/-- Finite physical trial on an arbitrary list, with the near-saturation
and local norm estimate for the same joint input. The upper and lower bounds
are integrated over the actual masks. -/
theorem trial_record (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L)
    (hm : 0<m) (hn : 0<n) (ρ : Entropy.DensityMatrix d) (δ η : ℝ)
    (P : Mask → Fin (n*m) → Matrix d d ℂ)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2)))
    (eff : ∀ b i, coreMask A b i=false → 0≤P b i ∧ P b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update (coreMask A b) i true) (noise A Y)).map (P b i)=P b i ∧
      (MaskAction.conditionalChannel (coreMask A b) (noise A Y)).map (P b i)≤ (1+Q.k*Q.u)⁻¹ • 1)
    (near : (((n*m:ℕ):ℝ))*(Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ)≤
      mean (deficit (system A h₂ Y hd) ρ) Q.l) :
    let t := 15/Q.L
    let r := 1/Real.sqrt m
    let old := fun b i => 1-((output A Y ρ (Function.update (coreMask A b) i true)).matrix*P b i).trace.re
    let oldAvg := (1-t)*mean (fun b => ∑ i, if i ∈ completion A b then 0 else old b i) Q.l/((n*m:ℕ):ℝ)
    ∃ R : Assignment A, R.Packed Q.root ∧ ∀ z, 0<z → z<Q.l →
      wordBound Q.l t Q.theta Q.L δ η r z ≤ R.wordRate Q.l t ∧
      R.infoRate Q.l t ≤ ShortfallBudget.memoryBound Q.l Q.theta Q.L (Real.log (1+Q.k*Q.u^2)) δ r ∧
      R.errorRate Q.l t ≤ rejectionBound Q.theta (centerBound Q.l t Q.theta Q.L δ η r z) oldAvg := by
  intro t r o oldAvg
  let N := n*m
  let M := Fin N → Bool
  let C := completion A
  let S := system A h₂ Y hd
  let f := deficit S ρ
  let k := (1+Q.k*Q.u)⁻¹
  let z (b c : M) := state S ρ (joinMask (bits (C b)) c)
  let err (b c : M) (i : Fin N) := residualRejection (z b c) (P b i) k
  have lp : 0<Q.L := by linarith only [big]
  have tp : 0<t := div_pos (by norm_num) lp
  have ts : 2*t<1 := by
    change 2*(15/Q.L)<1
    rw [←mul_div_assoc,div_lt_one lp]
    linarith only [big]
  have hl : Q.l∈Set.Icc 0 1 := ⟨by linarith only [Q.retention_lo],by linarith only [Q.retention_hi]⟩
  have ht : t∈Set.Icc 0 1 := ⟨tp.le,by linarith only [ts]⟩
  have np := Nat.mul_pos hn hm
  have Kp : 0 < 1+Q.k*Q.u := by linarith only [mul_pos Q.kpos Q.u_pos]
  have kp : 0<k := inv_pos.mpr Kp
  have θeq : Q.theta=Real.log (1+Q.k*Q.u) := Q.theta_eq.trans (congrArg Real.log Q.ratio.symm)
  have ke : k=Real.exp (-Q.theta) := by rw [θeq,Real.exp_neg,Real.exp_log Kp]
  have Hk : (p:ℝ)*k=Q.root := by
    have h := (eq_div_iff Q.root_pos.ne').mp Q.ratio
    dsimp only [k]
    field_simp [Kp.ne']
    exact h.symm
  choose R gain0 mem0 good pack born same using fun (b c : M) =>
    fourier_record A Y h₂ hd ρ b c (P b) k kp (eff b)
  refine ⟨R, fun b c => ⟨good b c, Hk ▸ pack b c⟩,?_⟩
  intro width hw hwlt
  have bind (b : M) : bits (C b)=coreMask A b := completion_bits A b
  have fresh (a : QueryLaw.Row C) : coreMask A a.1 a.2.2.val=false := by
    rw [←bind]
    exact (Bool.or_eq_false_iff.mp a.2.2.property).1
  have grow (a : QueryLaw.Row C) := eff _ _ (fresh a)
  have dated (b c : M) (i : Fin N) (hi : joinMask (bits (C b)) c i=false) :
      o b i=1-((state S ρ (Function.update (joinMask (bits (C b)) c) i true)).matrix*P b i).trace.re := by
    rw [bind] at hi ⊢
    exact congrArg (fun y : ℂ => 1-y.re) (same b c i hi).symm
  have counted (b c : M) (i : Fin N) : k*(1-err b c i)=
      (P b i*CFC.sqrt (z b c).matrix*P b i*CFC.sqrt (z b c).matrix).trace.re := by
    dsimp only [err,residualRejection]
    rw [sub_sub_cancel]
    field_simp
  have jensen := physical_jensen S ρ C Q.l t Q.theta k hl ht np ke P err o
    (fun a => ⟨(grow a).1,(grow a).2.1⟩) (fun a =>
      ⟨dated _ _ _ a.2.2.property, counted _ _ _⟩)
  have med : mean (NonadditiveMeanCore.added C) Q.l ≤ (n:ℝ)*Real.sqrt m := by
    rw [show C=completion A from rfl, completion_mean]
    simpa using sum_le_sum (s:=univ) (fun j _ => size j)
  have bounds := variable_width_budget S ρ C ((n:ℝ)*Real.sqrt m) width hw
    (contains A) np Q.k Q.u Q.l t Q.theta Q.L (Real.log (1+Q.k*Q.u^2)) δ η med
    Q.kpos.le Q.u_pos Q.u_lt_one Q.contact hwlt (by linarith only [Q.retention_hi]) tp ts θeq
    (by linarith only [Q.rate,lp]) Q.L_eq rfl rad near
  have rr : ((n:ℝ)*Real.sqrt m)/(N:ℝ)=r := by
    have hr := Real.sq_sqrt (Nat.cast_nonneg m)
    dsimp only [N,r]
    push_cast
    field_simp [(Nat.cast_pos.mpr hn : (0:ℝ)<n).ne', (Nat.cast_pos.mpr hm : (0:ℝ)<m).ne',
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne']
    nlinarith
  dsimp only at bounds jensen
  rw [rr] at bounds
  constructor
  · refine bounds.1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    apply MemoryBudget.mean_le hl
    intro b
    apply MemoryBudget.mean_le ht
    intro c
    change f (joinMask (bits (C b)) c)-f (bits (C b)) ≤ _
    rw [bind]
    exact gain0 b c
  constructor
  · refine le_trans ?_ bounds.2.1
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := MemoryBudget.mean_le hl (fun b => MemoryBudget.mean_le ht (mem0 b))
    change joint Q.l t (fun b c => (R b c).information) ≤ joint Q.l t
      (fun b _ => (sites (coreMask A b)).card*Real.log (p:ℝ)-2*f (coreMask A b)) at h
    rw [IntegratedRecovery.joint_first] at h
    change joint Q.l t (fun b c => (R b c).information) ≤
      mean (fun b => ((C b).card:ℝ)*Q.L-2*f (bits (C b))) Q.l
    simp only [bind,Q.L_eq]
    exact h
  · have he (b c : M) : (∑ j, ∑ i, (R b c).error j i) =
        ∑ i, if joinMask (bits (C b)) c i then 0 else err b c i := by
      simp_rw [born b c]
      dsimp only [err,z]
      rw [bind]
      exact sum_rows A b c (fun i => residualRejection (output A Y ρ (joinMask (coreMask A b) c)) (P b i) k)
    change joint Q.l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / (N:ℝ) ≤ _
    simp_rw [he]
    apply jensen.trans
    unfold rejectionBound
    gcongr
    exact bounds.2.2

end Nonadditivity.DeterministicEntropy.Physical
