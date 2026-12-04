import CapacityGap.SMFiniteTiltLocal
import CapacityGap.SMWidePhysicalSecants

/-! The finite spectral-defect budget for the revised original-mask tests. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset MaskDerivative PhysicalSprinkling SMFiniteBin
open scoped Matrix ComplexOrder MatrixOrder

/-- The actual one-site effects supplied by near-contact collision and divergence.
All averages use the same mask law and the same quantum input. -/
theorem wide_effects_of_means {p m : ℕ} [NeZero p] {d I : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K x ω : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hω : 0 < ω) (hω' : ω ≤ 1)
    (width : 125*x ≤ ω^4)
    (collisionMean : (∑ i, w i * (collision
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ) / K)) ≤ 1+7*x)
    (divergenceMean : Real.logb 2 K-2*x ≤ ∑ i,w i*(relativeEntropy
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ)/Real.log 2)) :
    let original i := MaskAction.conditionalChannel (mask i) S.U
    let restored i := MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U
    ∃ L : I → Mat d, (∀ i, 0 ≤ L i ∧ L i ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
      (original i).map (L i) ≤ K⁻¹ • (1 : Mat d) ∧ (restored i).map (L i) = L i) ∧
      (∑ i, w i*(1-(((restored i).output ρ).matrix * L i).trace.re)) ≤ 3*ω := by
  intro original restored
  let a i := (restored i).output ρ
  let b i := (original i).output ρ
  let τ i := collision (a i) (b i)/K
  let E i := relativeEntropy (a i) (b i)/Real.log 2
  let Δ i := ∑ r, SMBinWidth.pairMass (a i) (b i) r *
    SMBinWidth.defect (SMBinWidth.mismatch (a i) (b i) K r)
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have each (i : I) := SMFiniteBin.spectral_defect_bounds (a i) (b i) hK
    (MaskAffinity.adjacent_domination S.U (mask i) (site i) ρ)
  have nonneg : 0 ≤ ∑ i, w i*Δ i := sum_nonneg fun i _ => mul_nonneg (hw i) (each i).1
  have avg : 2*(∑ i, w i*Δ i) ≤ (∑ i,w i*τ i)-1 -
      Real.log 2*((∑ i,w i*E i)-Real.logb 2 K) := by
    have bound (i : I) : 2*Δ i ≤ τ i-1-Real.log 2*(E i-Real.logb 2 K) := by
      have e := (each i).2.1.trans (each i).2.2
      change Δ i ≤ (τ i-1-Real.log 2*(E i-Real.logb 2 K))/2 at e
      linarith only [e]
    calc
      _ = ∑ i,w i*(2*Δ i) := by simp only [mul_left_comm (w _) 2,←mul_sum]
      _ ≤ ∑ i,w i*(τ i-1-Real.log 2*(E i-Real.logb 2 K)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (hw i)
      _ = _ := by
        simp only [mul_sub,mul_one,Finset.sum_sub_distrib,mul_left_comm (w _) (Real.log 2),
          ←mul_sum,←sum_mul,hn,one_mul]
  change (∑ i,w i*τ i) ≤ 1+7*x at collisionMean
  change Real.logb 2 K-2*x ≤ ∑ i,w i*E i at divergenceMean
  have small : ∑ i,w i*Δ i ≤ 5*x := by
    nlinarith only [avg,collisionMean,hx,mul_le_mul_of_nonneg_left divergenceMean log2.le,
      mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) hx]
  obtain ⟨L, pack, hit⟩ := SMFiniteBin.original_mask_test S ρ mask site w hw hn hK hω hω'
  change (2:ℝ)^(-ω)*(max (1-5*Real.sqrt (∑ i,w i*Δ i)/ω) 0)^2 ≤
    ∑ i,w i*((a i).matrix*L i).trace.re at hit
  refine ⟨L,pack,?_⟩
  have root : 5*Real.sqrt (∑ i,w i*Δ i) ≤ ω^2 := by
    nlinarith only [Real.sq_sqrt nonneg,Real.sqrt_nonneg (∑ i,w i*Δ i),sq_nonneg ω,small,width,
      sq_nonneg (5*Real.sqrt (∑ i,w i*Δ i)-ω^2)]
  have dv : 5*Real.sqrt (∑ i,w i*Δ i)/ω ≤ ω := (div_le_iff₀ hω).mpr (by nlinarith only [root])
  have tail : 1-ω ≤ max (1-5*Real.sqrt (∑ i,w i*Δ i)/ω) 0 :=
    (sub_le_sub_left dv 1).trans (le_max_left _ _)
  have factor : 1-ω ≤ (2:ℝ)^(-ω) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [Real.add_one_le_exp (Real.log 2 * -ω),
      mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) hω.le]
  have absorb : 1-3*ω ≤ ∑ i,w i*((a i).matrix*L i).trace.re := by
    apply le_trans _ hit
    calc
      _ ≤ (1-ω)*(1-ω)^2 := by nlinarith only [sq_nonneg ω,mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr hω')]
      _ ≤ _ := mul_le_mul factor (pow_le_pow_left₀ (sub_nonneg.mpr hω') tail 2) (sq_nonneg _)
        (Real.rpow_nonneg (by norm_num) _)
  change (∑ i,w i*(1-((a i).matrix*L i).trace.re)) ≤ _
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hn]
  linarith only [absorb]

end Nonadditivity.SMFiniteTilt
