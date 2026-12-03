import CapacityGap.SprinkledTrials
import CapacityGap.IntegratedRecovery

/-! A single finite trial's completely integrated physical entropy inequality. -/
noncomputable section
namespace Nonadditivity.TrialRecovery
open LocalChart SprinkledTrials MaskDerivative PhysicalSprinkling SprinkledMask RegularMasks
open Finset QueryAccounting TrialBounds
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p g : ℕ} [Fact p.Prime] (A : Chart p g)

theorem bound (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L) (hg : 0<g)
    (T : Trial A) (δ ω : ℝ) (hω : 0≤ω)
    (P : (T.block hg).Query → (T.block hg).mat)
    (eff : ∀ a,0≤P a ∧ P a≤1 ∧ ((T.block hg).extendedChannel a).map (P a)=P a ∧
      ((T.block hg).channel a.1).map (P a)≤((1+Q.k*Q.u)⁻¹*Real.exp ω) • 1)
    (near : (((T.copies+1)*(2*g^2):ℕ):ℝ)*(Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ)≤
      A.meanDeficit T.copies T.state Q.l) :
    let n := T.copies+1
    let m := 2*g^2
    let t := 15/Q.L
    let η := UniformRadial.slack p g
    let r := 1/(g:ℝ)
    let X := T.block hg
    let old := (1-t)*X.mean Q.l (fun a => 1-((X.extra a).matrix*P a).trace.re)
    let bad := joint Q.l t (fun b c : Fin (n*m) → Bool => ((SprinkledRecovery.regularBlocks A.recoveryFrame b c)ᶜ.card:ℝ))/(n:ℝ)
    ShortfallBudget.wordBound Q.l t Q.theta Q.L δ η r/3 ≤
      ShortfallBudget.memoryBound Q.l Q.theta Q.L (Real.log (1+Q.k*Q.u^2)) δ r +
      (((Real.log 2/3)*(200*SprinkledTrials.wordBound p))/(m:ℝ) +
        ((78:ℝ)/10/Q.L)*(ω+Real.log 2) +
        49*ShortfallBudget.errorBound ω Q.theta (ShortfallBudget.centerBound Q.l t Q.theta Q.L δ η r) old +
        bad*(Q.L/3)) := by
  intro n m t η r X oldAvg badRate
  let C := @LocalChart.complete n m A.C
  let S := A.system n
  let k := (1+Q.k*Q.u)⁻¹*Real.exp ω
  let N := n*m
  let F := deficit S T.state
  let M := Fin N → Bool
  let z (b c : M) := state S T.state (joinMask (bits (C b)) c)
  let E := extend X P
  let err (b c : M) (i : Fin N) := rejection A.recoveryFrame (z b c) (E b i) k
  let o := old X P
  let atom := Real.log 2/3*(200*SprinkledTrials.wordBound p)
  let ao := (78:ℝ)/10/Q.L
  let bad (b c : M) := ((SprinkledRecovery.regularBlocks A.recoveryFrame b c)ᶜ.card:ℝ)
  have llo := Q.retention_lo
  have lhi := Q.retention_hi
  have lp : 0<Q.L := by linarith only [big]
  have tp : 0<t := div_pos (by norm_num) lp
  have ts : t<1/2 := (div_lt_iff₀ lp).mpr (by linarith only [big])
  have hl : Q.l∈Set.Icc 0 1 := ⟨by linarith only [llo],by linarith only [lhi]⟩
  have ht : t∈Set.Icc 0 1 := ⟨tp.le,by linarith only [ts]⟩
  have nn : 0<n := Nat.succ_pos _
  have mp : 0<m := by dsimp only [m]; positivity
  have np := Nat.mul_pos nn mp
  have Kp : 0 < 1+Q.k*Q.u := by linarith only [mul_pos Q.kpos Q.u_pos]
  have kp : 0<k := mul_pos (inv_pos.mpr Kp) (Real.exp_pos _)
  have θeq : Q.theta=Real.log (1+Q.k*Q.u) := Q.theta_eq.trans (congrArg Real.log Q.ratio.symm)
  have ke : k=Real.exp (ω-Q.theta) := by rw [θeq,Real.exp_sub,Real.exp_log Kp]; ring
  have hH : 1≤Q.root := by
    rw [Q.root_eq]
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos).ne')
  have Hk : (p:ℝ)*k=Q.root*Real.exp ω := by
    have h := (eq_div_iff Q.root_pos.ne').mp Q.ratio
    change _*((1+Q.k*Q.u)⁻¹*Real.exp ω)=_
    field_simp [Kp.ne']
    exact h.symm
  have test := extended_tests X P k eff
  have maskEstimate (b c : M) := estimate A.recoveryFrame (by positivity) T.state b c (E b) k Q.root ω kp hH hω
    (Q.L_eq ▸ Q.log_root) Hk (test b)
  have fresh (a : QueryLaw.Row C) : bits (C a.1) a.2.2.val=false := by
    exact (Bool.or_eq_false_iff.mp a.2.2.property).1
  have good (a : QueryLaw.Row C) := test _ _ (fresh a)
  have error := QueryLaw.physical S T.state C Q.l t Q.theta ω k hl ht np hω ke E err o
    (fun a => ⟨(good a).1,(good a).2.1⟩) (fun a => by
      refine ⟨?_,rejection_eq A.recoveryFrame (z _ _) (E _ _) kp⟩
      have e := ((maskEstimate a.1 a.2.1).1 a.2.2.val a.2.2.property).1
      exact (old_physical X P _ _).trans (congrArg (fun y : ℂ => 1-y.re) e.symm))
  have count_eq : (A.recoveryFrame.wordCount : ℝ) = SprinkledTrials.wordBound p := by
    simp [Chart.recoveryFrame, SprinkledTrials.wordBound]
  have point (b c : M) :
      (F (joinMask (bits (C b)) c)-F (bits (C b)))/3 ≤ (C b).card*Q.L-2*F (bits (C b))+
      ((n:ℝ)*atom+(n:ℝ)*(ao*(m:ℝ))*(ω+Real.log 2)+49*(∑ i,if joinMask (bits (C b)) c i then 0 else err b c i)+bad b c*((m:ℝ)*Q.L/3)) := by
    simpa only [Q.L_eq,ao,SprinkledGeometry.coreMask,sites_bits,count_eq] using (maskEstimate b c).2
  have integrated := IntegratedRecovery.integrate C F Q.l t Q.L atom ao ω hl ht nn mp err bad point
  have fnear : (N:ℝ)*(Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ) ≤ mean F Q.l := by
    apply near.trans_eq
    change (∑ b : M, Tilt.maskMass Q.l b*(Real.log (Fintype.card (Fin n→A.R))-
      (state S T.state (bits (sites b))).vonNeumann))=_
    simp_rw [bits_sites]
    rfl
  have rad := A.physical_radial n np T.state T.full_rank Q.u Q.u_pos.le Q.u_lt_one.le
  rw [←Q.k_eq] at rad
  have bounds := TrialBounds.physical S T.state C (n*(2*g)) (LocalChart.contains A.contains)
    (LocalChart.completion_cost A.C (fun b => (A.cost b).le)) np Q.k Q.u Q.l t Q.theta Q.L
    (Real.log (1+Q.k*Q.u^2)) δ η Q.kpos.le Q.u_pos Q.u_lt_one Q.contact
    (by unfold ShortfallBudget.width; linarith only [llo]) (by linarith only [lhi])
    tp (by linarith only [ts]) θeq (by linarith only [Q.rate,lp]) Q.L_eq rfl rad fnear
  have rr : ((n*(2*g):ℕ):ℝ)/(N:ℝ)=r := by
    dsimp only [N,m,r]
    push_cast
    field_simp [(Nat.cast_pos.mpr nn : (0:ℝ)<n).ne',(Nat.cast_pos.mpr hg : (0:ℝ)<g).ne']
  dsimp only at bounds error
  rw [rr] at bounds
  have om := oldMean X P Q.l t
  change (1-t)*mean (fun b => ∑ i,if i∈C b then 0 else o b i) Q.l/(N:ℝ)=oldAvg at om
  rw [om] at error
  have finalErr : average C Q.l t err/(N:ℝ) ≤ ShortfallBudget.errorBound ω Q.theta
      (ShortfallBudget.centerBound Q.l t Q.theta Q.L δ η r) oldAvg := error.trans <| by
    unfold ShortfallBudget.errorBound
    gcongr
    exact bounds.2.2
  refine (div_le_div_of_nonneg_right bounds.1 (by norm_num : (0:ℝ)≤3)).trans (integrated.trans ?_)
  apply add_le_add bounds.2.1
  apply add_le_add_left
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left finalErr (by norm_num)

end Nonadditivity.TrialRecovery
