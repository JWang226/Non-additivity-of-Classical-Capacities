import CapacityGap.SMPhysicalRowsRecord
import CapacityGap.SMPhysicalRowsBudget
import CapacityGap.SMPhysicalRowsAcceptance
import CapacityGap.NonadditiveFrameInput
import CapacityGap.IntegratedRecovery

/-! Averaging the common physical record over the completed mask and independent
sprinkling. The entropy, information and row-error rates all refer to that record. -/
noncomputable section
namespace Nonadditivity.SMPhysicalRows
open LocalChart SprinkledTrials PhysicalSprinkling SprinkledMask SprinkledGeometry
open SprinkledRecovery TrialBounds QueryAccounting RegularMasks MaskDerivative Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : RecoveryFrame p m)
abbrev Assignment (n : ℕ) := (b c : Fin (n*m) → Bool) → Record A b c

namespace Assignment
variable {A} (R : Assignment A n)

def wordRate (l t : ℝ) := joint l t (fun b c => Entropy.shannon (R b c).prob) / ((n*m:ℕ):ℝ)
def infoRate (l t : ℝ) := joint l t (fun b c => (R b c).information) / ((n*m:ℕ):ℝ)
def errorRate (l t : ℝ) := joint l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / ((n*m:ℕ):ℝ)

def Packed (H : ℝ) : Prop := ∀ b c,
  (∀ j i y, 0 ≤ (R b c).effect j i y ∧ (R b c).effect j i y ≤ 1) ∧
  (∀ j i, ∑ y, (R b c).effect j i y ≤ H • 1)

end Assignment

set_option maxHeartbeats 1500000 in
/-- For a near-saturating physical input, choose one Fourier record for each pair
of masks. All secant widths control the same assignment. -/
theorem trial_record (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L) (hm : 0<m)
    (T : A.Trial) (δ η : ℝ) (P : (T.block hm).Query → (T.block hm).mat)
    (size : mean (NonadditiveMeanCore.added A.C) Q.l ≤ Real.sqrt m)
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
      Complex.normSq (T.state.matrix * (A.system (T.copies+1)).W v).trace) ≤
      Real.exp ((((T.copies+1)*m : ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2)))
    (eff : ∀ a,0≤P a ∧ P a≤1 ∧ ((T.block hm).extendedChannel a).map (P a)=P a ∧
      ((T.block hm).channel a.1).map (P a)≤ (1+Q.k*Q.u)⁻¹ • 1)
    (near : (((T.copies+1)*m:ℕ):ℝ)*(Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ)≤
      A.meanDeficit T.copies T.state Q.l) :
    let t := 15/Q.L
    let r := 1/Real.sqrt m
    let X := T.block hm
    let oldAvg := (1-t)*X.mean Q.l (fun a => 1-((X.extra a).matrix*P a).trace.re)
    ∃ R : Assignment A (T.copies+1), R.Packed Q.root ∧ ∀ z, 0<z → z<Q.l →
      wordBound Q.l t Q.theta Q.L δ η r z ≤ R.wordRate Q.l t ∧
      R.infoRate Q.l t ≤ ShortfallBudget.memoryBound Q.l Q.theta Q.L (Real.log (1+Q.k*Q.u^2)) δ r ∧
      R.errorRate Q.l t ≤ rejectionBound Q.theta (centerBound Q.l t Q.theta Q.L δ η r z) oldAvg := by
  intro t r X oldAvg
  let n := T.copies+1
  let N := n*m
  let M := Fin N → Bool
  let C := @LocalChart.complete n m A.C
  let S := A.system n
  let F := deficit S T.state
  let k := (1+Q.k*Q.u)⁻¹
  let z (b c : M) := state S T.state (joinMask (bits (C b)) c)
  let E := extend X P
  let err (b c : M) (i : Fin N) := rejection A (z b c) (E b i) k
  let o := old X P
  have lp : 0<Q.L := by linarith only [big]
  have tp : 0<t := div_pos (by norm_num) lp
  have ts : 2*t<1 := by
    change 2*(15/Q.L)<1
    rw [←mul_div_assoc,div_lt_one lp]
    linarith only [big]
  have hl : Q.l∈Set.Icc 0 1 := ⟨by linarith only [Q.retention_lo],by linarith only [Q.retention_hi]⟩
  have ht : t∈Set.Icc 0 1 := ⟨tp.le,by linarith only [ts]⟩
  have nn : 0<n := Nat.succ_pos _
  have np := Nat.mul_pos nn hm
  have Kp : 0 < 1+Q.k*Q.u := by linarith only [mul_pos Q.kpos Q.u_pos]
  have kp : 0<k := inv_pos.mpr Kp
  have θeq : Q.theta=Real.log (1+Q.k*Q.u) := Q.theta_eq.trans (congrArg Real.log Q.ratio.symm)
  have ke : k=Real.exp (-Q.theta) := by rw [θeq,Real.exp_neg,Real.exp_log Kp]
  have Hk : (p:ℝ)*k=Q.root := by
    have h := (eq_div_iff Q.root_pos.ne').mp Q.ratio
    dsimp only [k]
    field_simp [Kp.ne']
    exact h.symm
  have test := extended_tests X P k eff
  choose R gain0 mem0 good pack born same using fun (b c : M) =>
    fourier_record A T.state b c (E b) k kp (test b)
  refine ⟨R, fun b c => ⟨good b c, Hk ▸ pack b c⟩,?_⟩
  intro width hw hwlt
  have fresh (a : QueryLaw.Row C) : bits (C a.1) a.2.2.val=false :=
    (Bool.or_eq_false_iff.mp a.2.2.property).1
  have grow (a : QueryLaw.Row C) := test _ _ (fresh a)
  have jensen := physical_jensen S T.state C Q.l t Q.theta k hl ht np ke E err o
    (fun a => ⟨(grow a).1,(grow a).2.1⟩) (fun a => by
      refine ⟨?_,rejection_eq A (z _ _) (E _ _) kp⟩
      exact (old_physical X P _ _).trans (congrArg (fun y : ℂ => 1-y.re) (same _ _ _ a.2.2.property).symm))
  have med : mean (NonadditiveMeanCore.added C) Q.l ≤ (n:ℝ)*Real.sqrt m :=
    (NonadditiveMeanCore.block_mean A.C A.contains n Q.l).le.trans
      (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg n))
  have bounds := variable_width_budget S T.state C ((n:ℝ)*Real.sqrt m) width hw
    (LocalChart.contains A.contains) np Q.k Q.u Q.l t Q.theta Q.L
    (Real.log (1+Q.k*Q.u^2)) δ η med Q.kpos.le Q.u_pos Q.u_lt_one Q.contact
    hwlt (by linarith only [Q.retention_hi]) tp ts θeq (by linarith only [Q.rate,lp]) Q.L_eq rfl rad near
  have rr : ((n:ℝ)*Real.sqrt m)/(N:ℝ)=r := by
    have hr := Real.sq_sqrt (Nat.cast_nonneg m)
    dsimp only [N,r]
    push_cast
    field_simp [(Nat.cast_pos.mpr nn : (0:ℝ)<n).ne', (Nat.cast_pos.mpr hm : (0:ℝ)<m).ne',
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne']
    nlinarith
  dsimp only at bounds jensen
  rw [rr] at bounds
  have om := oldMean X P Q.l t
  change (1-t)*mean (fun b => ∑ i,if i∈C b then 0 else o b i) Q.l/(N:ℝ)=oldAvg at om
  rw [om] at jensen
  constructor
  · refine bounds.1.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact MemoryBudget.mean_le hl (fun b => MemoryBudget.mean_le ht (gain0 b))
  constructor
  · refine le_trans ?_ bounds.2.1
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := MemoryBudget.mean_le hl (fun b => MemoryBudget.mean_le ht (mem0 b))
    change joint Q.l t (fun b c => (R b c).information) ≤ joint Q.l t
      (fun b _ => (sites (coreMask A b)).card*Real.log (p:ℝ)-2*F (coreMask A b)) at h
    simpa only [IntegratedRecovery.joint_first,coreMask,sites_bits, ←Q.L_eq] using h
  · have he (b c : M) : (∑ j, ∑ i, (R b c).error j i) =
        ∑ i, if joinMask (bits (C b)) c i then 0 else err b c i := by
      simp_rw [born b c]
      exact sum_rows A b c (err b c)
    change joint Q.l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / (N:ℝ) ≤ _
    simp_rw [he]
    apply jensen.trans
    unfold rejectionBound
    gcongr
    exact bounds.2.2

end Nonadditivity.SMPhysicalRows
