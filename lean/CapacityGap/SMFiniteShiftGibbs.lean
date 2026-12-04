import CapacityGap.SMFiniteShiftSupport
import CapacityGap.SMFiniteShiftRight

/-! The finite entropy variational estimate for an arbitrary positive spectral multiplier. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem on_left (U : unitary (Mat d)) (u s : d → ℝ) {z : ℂ} (hz : z.re=0) :
    flow (terms U (fun i => (u i:ℂ))) s z = spectral U u*(phase U s z : Mat d) := by
  simpa only [hz,zero_mul,Real.exp_zero,mul_one] using (flow_factor U u s z).1

private theorem radial_one {x : ℝ} (hx : 0≤x) :
    x * Real.exp (-(Real.log x)/2) = Real.sqrt x := by
  rcases hx.eq_or_lt with eq | pos
  · simp [←eq]
  rw [neg_div,Real.exp_neg,Real.exp_half,Real.exp_log pos]
  calc
    _ = (Real.sqrt x*Real.sqrt x)*(Real.sqrt x)⁻¹ := congrArg (· * (Real.sqrt x)⁻¹) (Real.mul_self_sqrt hx).symm
    _ = _ := by rw [mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr pos).ne',mul_one]

private theorem radial_two {x : ℝ} (hx : 0≤x) :
    live x * Real.exp (Real.log x/4) = Real.sqrt (Real.sqrt x) := by
  rcases hx.eq_or_lt with eq | pos
  · simp [←eq,live]
  rw [live, if_neg pos.ne',one_mul,show Real.log x/4=(Real.log x/2)/2 by ring,
    Real.exp_half,Real.exp_half,Real.exp_log pos]

/-- A square-trace variational bound. The reference may be singular.
The four-factor interpolation supplies the trace estimate directly in
finite dimension. Relative entropy is in nats. -/
theorem tilted_trace (a b : DensityMatrix d) {K : ℝ} (dom : a.matrix ≤ K • b.matrix)
    (U : unitary (Mat d)) (g : d → ℝ) (hg : ∀ i, 0<g i)
    (positive : 0 < (spectral U g*root b*spectral U g*root b).trace.re) :
    Real.exp (2*(a.matrix*spectral U (fun i => Real.log (g i))).trace.re-relativeEntropy a b) ≤
      (spectral U g*root b*spectral U g*root b).trace.re := by
  let V := basis a
  let W := basis b
  let mask (i : d) := live (b.weights i)
  let P := spectral W mask
  let sa (i : d) := -(Real.log (a.weights i))/2
  let sb (i : d) := Real.log (b.weights i)/4
  let sg (i : d) := Real.log (g i)
  let X := terms V (fun i => (a.weights i:ℂ))
  let Y := terms W (fun i => (mask i:ℂ))
  let Z := terms U (fun _ => (1:ℂ))
  let H := spectral U sg
  let E := spectral U g
  let budget := (E*root b*E*root b).trace.re
  have hs := support a b dom
  change a.matrix*P=a.matrix ∧ P*a.matrix=a.matrix ∧ P*P=P ∧ Pᴴ=P ∧ P≤1 at hs
  obtain ⟨aP,Pa,Psq,Ph,Ple⟩ := hs
  have sx : (∑ i,X i) = a.matrix := (sum_terms_one V _).trans (spectral_weights a)
  have sy : (∑ i,Y i) = P := sum_terms_one W _
  have sz : (∑ i,Z i) = 1 := (sum_terms_one U _).trans (spec_one U)
  have zero : ((∑ i,X i)*(∑ i,Y i)*(∑ i,Z i)*(∑ i,Y i)).trace=1 := by
    rw [sx,sy,sz,aP,Matrix.mul_one,aP,a.normalized]
  have atLeft (z : ℂ) (hz : z.re=0) :
      ‖(flow X sa z*flow Y sb z*flow Z sg z*flow Y sb z).trace‖ ≤ 1 := by
    have st : flow X sa z = a.matrix*(phase V sa z:Mat d) :=
      (on_left V a.weights sa hz).trans (by dsimp only [V]; rw [spectral_weights])
    have mid : flow Y sb z = P*(phase W sb z:Mat d) := on_left W mask sb hz
    have endp : flow Z sg z = (phase U sg z:Mat d) := by
      have he := on_left U (fun _ => 1) sg hz
      change flow Z sg z = spec U (fun _ => 1)*(phase U sg z:Mat d) at he
      rwa [spec_one,Matrix.one_mul] at he
    have unit (S : unitary (Mat d)) : (S:Mat d)ᴴ*(S:Mat d) ≤ 1 :=
      (Unitary.coe_star_mul_self S).le
    have pm : (P*(phase W sb z:Mat d))ᴴ*(P*(phase W sb z:Mat d)) ≤ 1 :=
      contraction_mul _ _ (by rw [Ph,Psq]; exact Ple) (unit _)
    have hit := state_trace_contraction a _ (contraction_mul _ _ (contraction_mul _ _
      (contraction_mul _ _ (unit (phase V sa z)) pm) (unit (phase U sg z))) pm)
    simpa only [st,mid,endp,Matrix.mul_assoc] using hit
  let T := spectral W (fun i => Real.sqrt (Real.sqrt (b.weights i)))
  let R := spectral U (fun i => Real.sqrt (g i))
  have tt : T^2 = root b := by
    rw [sq,spectral_mul]
    exact congrArg (spectral W) (funext fun i => Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have rr : R^2 = E := by
    rw [sq,spectral_mul]
    exact congrArg (spectral U) (funext fun i => Real.mul_self_sqrt (hg i).le)
  have atRight (z : ℂ) (hz : z.re=1) :
      ‖(flow X sa z*flow Y sb z*flow Z sg z*flow Y sb z).trace‖ ≤ Real.sqrt budget := by
    let u := phase V sa z
    let v := phase W sb z
    let w := phase U sg z
    have rx : flow X sa z = root a*(u:Mat d) := by
      simpa only [hz,one_mul,sa,radial_one (a.weights_nonneg _)] using (flow_factor V a.weights sa z).1
    have ry := flow_factor W mask sb z
    change flow Y sb z = spectral W (fun i => mask i*Real.exp (z.re*sb i))*(v:Mat d) ∧ _ at ry
    simp only [hz,one_mul,mask,sb,radial_two (b.weights_nonneg _)] at ry
    change flow Y sb z = T*(v:Mat d) ∧ T*(v:Mat d)=(v:Mat d)*T at ry
    have rz : flow Z sg z = E*(w:Mat d) := by
      simpa only [hz,one_mul,sg,Real.exp_log (hg _)] using (flow_factor U (fun _=>1) sg z).1
    have commute : R*(w:Mat d) = (w:Mat d)*R := by
      change spec U _*spec U _ = spec U _*spec U _
      rw [spec_mul,spec_mul]
      exact congrArg (spec U) (funext fun _ => mul_comm _ _)
    have remid : E*(w:Mat d) = R*(w:Mat d)*R := by
      rw [←rr,sq,Matrix.mul_assoc]
      calc
        _ = R*((w:Mat d)*R) := congrArg (R * ·) commute
        _ = _ := (Matrix.mul_assoc _ _ _).symm
    have test := right_boundary_hs (root a) T R (root_psd a).isHermitian
      (spectral_psd W _ (fun i => Real.sqrt_nonneg _)).isHermitian
      (spectral_psd U _ (fun i => Real.sqrt_nonneg _)).isHermitian
      (by rw [sq,root_sq,a.normalized,Complex.one_re]) u v w
    rw [tt,rr] at test
    rw [rx,rz,remid]
    calc
      _ = ‖(root a*(u:Mat d)*(v:Mat d)*T*R*(w:Mat d)*R*T*(v:Mat d)).trace‖ := by
        have pair : root a*(u:Mat d)*(T*(v:Mat d)) = root a*(u:Mat d)*(v:Mat d)*T := by
          calc
            _ = (root a*(u:Mat d))*((v:Mat d)*T) := congrArg (root a*(u:Mat d) * ·) ry.2
            _ = _ := (Matrix.mul_assoc _ _ _).symm
        rw [ry.1,pair]
        simp only [Matrix.mul_assoc]
      _ ≤ _ := test
  have interp := four_boundary X Y Z Y sa sb sg sb (Real.sqrt_pos.mpr positive) zero atLeft atRight
  dsimp only at interp
  rw [sx,sy,sz] at interp
  have dx : (∑ i,(sa i:ℂ) • X i) = (-(1/2):ℂ) • (logState a * a.matrix) := by
    rw [sum_terms]
    conv_rhs => rw [←spectral_weights a,logState,spectral_mul]
    change spec V _ = (-(1/2):ℂ) • spec V _
    rw [spec_smul]
    apply congrArg (spec V)
    funext i
    dsimp only [sa,Function.comp_apply]
    push_cast
    ring
  have dy : (∑ i,(sb i:ℂ) • Y i) = (1/4:ℂ) • logState b := by
    rw [sum_terms]
    change spec W _ = (1/4:ℂ) • spec W _
    rw [spec_smul]
    apply congrArg (spec W)
    funext i
    by_cases h : b.weights i=0 <;> (simp [sb,mask,live,h,Function.comp_apply]; try ring)
  have dz : (∑ i, (sg i:ℂ) • Z i) = H := by simp only [Z,sum_terms,mul_one]; rfl
  rw [dx,dy,dz] at interp
  have rotate (M : Mat d) : (a.matrix*M*P).trace=(a.matrix*M).trace := by
    rw [Matrix.trace_mul_cycle,Pa]
  have result : -((a.matrix*logState a).trace.re)/2 + ((a.matrix*logState b).trace.re)/2 +
      (a.matrix*H).trace.re ≤ Real.log (Real.sqrt budget) := by
    have logP : logState a*a.matrix*P = logState a*a.matrix := by rw [Matrix.mul_assoc,aP]
    have negc (x : ℂ) : ((-(1/2):ℂ)*x).re = -x.re/2 := by
      rw [show (-(1/2):ℂ) = ((-(1/2):ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]; ring
    have quarter (x : ℂ) : ((1/4:ℂ)*x).re=x.re/4 := by
      rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]; ring
    simp only [Matrix.mul_one,aP,Matrix.smul_mul,Matrix.mul_smul,logP,Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul,rotate, Matrix.trace_mul_comm (logState a) a.matrix,
      Complex.add_re, negc, quarter] at interp
    linarith only [interp]
  rw [Real.log_sqrt positive.le] at result
  apply (Real.le_log_iff_exp_le positive).mp
  unfold relativeEntropy
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  linarith only [result]

end Nonadditivity.SMFiniteShift
