import CapacityGap.SMFiniteBin
import CapacityGap.SMFiniteContact

/-! Finite near-contact constants for the original omitted-site tests. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Entropy Affinity Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- Evaluating the exact stationary log ratio at η=x/√p. The conditions
η≤x and kη≤x hold for k=floor √p. -/
theorem stationary_ratio_near {k l x η δ : ℝ} (hk : 0 < k)
    (hl : 1/2 ≤ l) (hl' : l ≤ 0.51) (hx : 0 < x) (hx' : x ≤ 1/8)
    (hη : 0 < η) (ηx : η ≤ x) (kη : k*η ≤ x) (hδ : δ ≤ η*x) :
    k*(-Real.log (1-η)+Real.log 2*δ/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η))
      ≤ 1+7*x := by
  let a := 1 + ((1-l)/l)*η
  let L := Real.log (1+k*η/a)
  have lpos : 0 < l := by linarith
  have wpos : 0 < 1-l := by linarith
  have ratio : (1-l)/l ≤ 1 := (div_le_iff₀ lpos).mpr (by linarith)
  have ap : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_nonneg wpos.le lpos.le) hη.le)
  have aub : a ≤ 1+η := by
    dsimp [a]; linarith only [mul_le_mul_of_nonneg_right ratio hη.le]
  have lp : 0 < L := Real.log_pos (lt_add_of_pos_right _ (div_pos (mul_pos hk hη) ap))
  have gap : 0 < 1-η := by linarith
  have logbound : -Real.log (1-η) ≤ η*(1+2*η) := by
    have t := Real.log_le_sub_one_of_pos (inv_pos.mpr gap)
    rw [Real.log_inv] at t
    apply t.trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ gap]
    nlinarith only [mul_nonneg (sq_nonneg η) (show 0 ≤ 1-2*η by linarith)]
  have delta : Real.log 2*δ/(1-l) ≤ 2*η*x := by
    apply (div_le_iff₀ wpos).mpr
    calc
      _ ≤ Real.log 2*(η*x) := mul_le_mul_of_nonneg_left hδ (Real.log_pos (by norm_num)).le
      _ ≤ 2*η*x*(1-l) := by
        have lt : Real.log 2 ≤ 2*(1-l) := by linarith only [hl',Real.log_two_lt_d9]
        nlinarith only [mul_le_mul_of_nonneg_right lt (mul_nonneg hη.le hx.le)]
  have num : -Real.log (1-η)+Real.log 2*δ/(1-l) ≤ η*(1+4*x) := by
    nlinarith only [delta,logbound,mul_le_mul_of_nonneg_left ηx hη.le]
  have aval : 0 < a+k*η := add_pos ap (mul_pos hk hη)
  have scale : k*η ≤ L*(1+2*x) := by
    have lower := Real.one_sub_inv_le_log_of_pos (show 0 < 1+k*η/a by positivity)
    have eq : 1-(1+k*η/a)⁻¹ = k*η/(a+k*η) := by
      rw [one_add_div ap.ne',inv_div]
      field_simp [aval.ne']; ring
    rw [eq,div_le_iff₀ aval] at lower
    exact lower.trans (mul_le_mul_of_nonneg_left (by linarith only [aub,ηx,kη]) lp.le)
  change k*_ / L ≤ _
  rw [div_le_iff₀ lp]
  calc
    _ ≤ k*(η*(1+4*x)) := mul_le_mul_of_nonneg_left num hk.le
    _ = k*η*(1+4*x) := by ring
    _ ≤ L*(1+2*x)*(1+4*x) := mul_le_mul_of_nonneg_right scale (by positivity)
    _ ≤ (1+7*x)*L := by
      have := mul_nonneg hx.le (show 0 ≤ 1-8*x by linarith only [hx'])
      nlinarith only [mul_nonneg lp.le this]


/-- The actual one-site effects supplied by near-contact collision and divergence.
All averages use the same mask law and the same quantum input. -/
theorem local_effects_of_means {p m : ℕ} [NeZero p] {d I : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] [Fintype I]
    (S : PhysicalSprinkling.System p m d) (ρ : DensityMatrix d)
    (mask : I → Fin m → Bool) (site : I → Fin m) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {K x ω : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hω : 0 < ω) (hω' : ω ≤ 1)
    (width : 150*x ≤ ω^4)
    (collisionMean : (∑ i, w i * (collision
      ((MaskAction.conditionalChannel (Function.update (mask i) (site i) true) S.U).output ρ)
      ((MaskAction.conditionalChannel (mask i) S.U).output ρ) / K)) ≤ 1+7*x)
    (divergenceMean : Real.logb 2 K-5*x ≤ ∑ i,w i*(relativeEntropy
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
  change Real.logb 2 K-5*x ≤ ∑ i,w i*E i at divergenceMean
  have small : ∑ i,w i*Δ i ≤ 6*x := by
    nlinarith only [avg,collisionMean,mul_le_mul_of_nonneg_left divergenceMean log2.le,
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
