import CapacityGap.SMFiniteTiltPhysical
import CapacityGap.SMFiniteTiltOmitted
import CapacityGap.SMWideTiltBin

/-! The finite original mask tests at the revised prime cutoff. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset MaskDerivative PhysicalSprinkling SMFiniteBin
open scoped Matrix ComplexOrder MatrixOrder

/-- Lemma S17 at its specified finite parameters. The rejection bound is
uniform in the joint input and in the number of constituent blocks. -/
theorem wide_original_effects {p m : ℕ} [Fact p.Prime] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p m d) (ρ : DensityMatrix d) (Q : QualitativeParameters.Bounds p)
    (hm : 0 < m) {ε : ℝ} (big : 336 ≤ Real.log (p:ℝ))
    (radial : ∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*P.W v).trace ≤
      (2:ℝ)^((m:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε))) :
    let K := (p:ℝ)/Q.root
    let h := fun v => mean (deficit P ρ) v / ((m:ℝ)*Real.log 2)
    let δ := Q.l*Real.logb 2 K - Real.logb 2 (1+Q.k*Q.u^2)/2+ε - h Q.l
    let ω := 4/(10^6*Real.log (p:ℝ))
    δ ≤ DeterministicCatalogue.sharpShortfall p →
    ∃ L : ((Fin m → Bool) × Fin m) → Mat d,
      (∀ j, 0 ≤ L j ∧ L j ≤ (2:ℝ)^(-ω) • (1 : Mat d) ∧
        (MaskAction.conditionalChannel j.1 P.U).map (L j) ≤ K⁻¹ • (1 : Mat d) ∧
        (MaskAction.conditionalChannel (Function.update j.1 j.2 true) P.U).map (L j) = L j) ∧
      (∑ j, omittedWeight Q.l j*(1-((state P ρ (Function.update j.1 j.2 true)).matrix*L j).trace.re)) ≤ 3*ω := by
  intro K h δ ω sat
  let u := (10^6:ℝ)*Real.log (p:ℝ)
  let x := (u^4)⁻¹
  have u10 : 10 ≤ u := by dsimp only [u]; linarith only [big]
  have up : 0 < u := by linarith
  have hx : 0 < x := inv_pos.mpr (pow_pos up 4)
  have hx' : x ≤ 0.09 := by
    have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ (10:ℝ)) u10 4
    exact (inv_le_iff_one_le_mul₀ (pow_pos up 4)).mpr (by linarith only [hpow])
  have hω : 0 < ω := div_pos (by norm_num) up
  have hω' : ω ≤ 1 := (div_le_iff₀ up).mpr (by linarith)
  have width : 125*x ≤ ω^4 := by
    change 125*(u^4)⁻¹ ≤ (4/u)^4
    rw [div_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by norm_num) (pow_nonneg up.le _)
  have margin : δ ≤ x^2/Real.sqrt p := by
    apply sat.trans_eq
    dsimp only [DeterministicCatalogue.sharpShortfall,x,u]
    rw [mul_inv,inv_pow,div_eq_mul_inv]
    ring
  classical
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have root1 := Real.one_le_sqrt.mpr hp1
  have rp : 0 < Real.sqrt p := by linarith
  have floorroot : Q.root ≤ Real.sqrt p := by
    rw [Q.root_eq]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by simpa only [sq] using Nat.sqrt_le p : (Nat.sqrt p)^2 ≤ p)
  have kpos : 0<K := div_pos (by linarith) Q.root_pos
  let η := x/Real.sqrt p
  have ηp : 0<η := div_pos hx rp
  have ηx : η ≤ x := div_le_self hx.le root1
  have kη : Q.root*η ≤ x := by
    change Q.root*(x/Real.sqrt p) ≤ x
    rw [←mul_div_assoc,div_le_iff₀ rp]
    nlinarith only [mul_le_mul_of_nonneg_right floorroot hx.le]
  have hη' : η≤1/2 := by linarith
  have half : 1/2 ≤ Q.l := by
    rw [Q.l_eq,Q.root_eq]
    exact SMContactRates.retention_half (Fact.out : p.Prime).one_lt
  have hl : 0 < Q.l := by linarith
  have hl' : Q.l < 1 := by linarith [Q.retention_hi]
  have mass := omitted_probability hm hl.le hl'
  apply wide_effects_of_means P ρ Prod.fst Prod.snd _ mass.1 mass.2 kpos hx.le hω hω' width
  · let r (T : Fin m → Bool) := Fintype.card {i : Fin m // i ∉ trueSites T}
    let e (T : Fin m → Bool) : Fin (r T) ≃ {i : Fin m // i ∉ trueSites T} := (Fintype.equivFin _).symm
    have contact : Q.l = Q.u*((p:ℝ)/Q.root)/(1+((p:ℝ)-1)*Q.u^2) := by
      rw [←Q.ratio,←Q.k_eq,Q.contact]
    have rad : ∑ v, Q.u^(univ.filter (fun i => v i ≠ 0)).card*Complex.normSq (ρ.matrix*P.W v).trace ≤
        Real.exp ((m:ℝ)*(Real.log 2*ε+Real.log (1+((p:ℝ)-1)*Q.u^2)/2)) := by
      rw [←Q.k_eq]
      apply radial.trans
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      apply (Real.exp_le_exp.mpr _)
      dsimp only [Real.logb]
      have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [h2]
      ring_nf
      exact le_rfl
    have H := original_mask_tilt P ρ hm r e Q.root_pos Q.u_pos Q.u_lt_one hl hl' ηp hη'
      (by rw [←Q.k_eq,←Q.ratio]) contact rad
    have truth (T : Fin m → Bool) : PhysicalSprinkling.bits (trueSites T) = T := by
      funext i; cases h : T i <;> simp [PhysicalSprinkling.bits,trueSites,h]
    have base (T : Fin m → Bool) : coreState P.U ρ (trueSites T) = state P ρ T := by
      change (MaskAction.conditionalChannel (PhysicalSprinkling.bits (trueSites T)) P.U).output ρ = _
      rw [truth]; rfl
    have localState (T : Fin m → Bool) (i : Fin m) :
        coreState P.U ρ (insert i (trueSites T)) = state P ρ (Function.update T i true) := by
      change (MaskAction.conditionalChannel (PhysicalSprinkling.bits (insert i (trueSites T))) P.U).output ρ = _
      have ins : PhysicalSprinkling.bits (insert i (trueSites T)) = Function.update T i true := by
        funext j
        by_cases eq : j=i
        · subst j; simp [PhysicalSprinkling.bits]
        · simp [PhysicalSprinkling.bits,trueSites,eq,Function.update_of_ne]
      rw [ins]; rfl
    let g (j : (Fin m → Bool) × Fin m) := collision (state P ρ (Function.update j.1 j.2 true)) (state P ρ j.1)/K
    change ∑ j, omittedWeight Q.l j*g j ≤ _
    have norm : ∑ j, omittedWeight Q.l j*g j =
        ((∑ T, Tilt.maskMass Q.l T * ∑ i, Q.root*collision
        (coreState P.U ρ (insert ((e T) i).val (trueSites T)))
        (coreState P.U ρ (trueSites T))/p)/(m:ℝ))/(1-Q.l) := by
      rw [omitted_average Q.l r e]
      simp only [g,localState,base,K,div_div_eq_mul_div]
      congr 2
      exact sum_congr rfl fun T _ => congrArg (Tilt.maskMass Q.l T * ·)
        (sum_congr rfl fun i _ => by ring)
    have deficit_eq :
        Q.l*Real.logb 2 ((p:ℝ)/Q.root) - Real.logb 2 (1+((p:ℝ)-1)*Q.u^2)/2+ε -
        (∑ T,Tilt.maskMass Q.l T*((Real.log (Fintype.card d)-
          (coreState P.U ρ (trueSites T)).vonNeumann)/Real.log 2))/m = δ := by
      simp only [base,δ,h,deficit,K,Q.k_eq,mean,Tilt.maskMass,MaskDerivative.bit,
        mul_div_assoc',←Finset.sum_div]
      ring
    dsimp only at H
    rw [deficit_eq] at H
    rw [norm]
    apply H.trans
    apply stationary_ratio_near Q.root_pos half Q.retention_hi hx (by linarith) ηp ηx kη
    simpa only [η,sq,div_mul_eq_mul_div] using margin
  · have big' : 336 ≤ Q.L := by rwa [Q.L_eq]
    have sec := SMPhysicalSecants.wide_mask_secants P ρ Q hm (θ:=0.01) big'
      (by norm_num) (by linarith only [Q.retention_hi]) radial sat
    have id := omitted_slope P ρ hm hl'
    change (∑ j, omittedWeight Q.l j*(relativeEntropy (state P ρ (Function.update j.1 j.2 true))
      (state P ρ j.1)/Real.log 2)) = deriv h Q.l at id
    apply LE.le.trans_eq _ id.symm
    simpa only [Q.L_eq] using sec.1

end Nonadditivity.SMFiniteTilt
