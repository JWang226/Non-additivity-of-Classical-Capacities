import CapacityGap.NonadditiveSingleWeight

/-! Local collision and spectral tests from the one radial weight of an
admissible form. Block dimensions and tensor exponents may vary independently. -/

noncomputable section
namespace Nonadditivity.NonadditiveSingleWeight
open Channels Collision Filter LocalTests
open scoped Matrix MatrixOrder ComplexOrder Topology

universe u
variable {p : ℕ} [NeZero p]

/-- Single Weyl moment supplied by a manuscript-admissible form. -/
def radialAt (X : Block p) (k u η : ℝ) : Prop :=
  (∑ j, u^(Finset.univ.filter (fun i => j i ≠ 0)).card*Complex.normSq (X.ρ.matrix*X.W j).trace) ≤
    Real.exp ((X.m:ℝ)*(η+Real.log (1+k*u^2)/2))

private theorem integrated (X : Block p) {q : ℕ} (hq : 0 < q) {u l s k η : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hl : 0 < l) (hl1 : l < 1)
    (hul : u ≤ l) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hrad : radialAt X k u η)
    (hslin : 0 ≤ 1-((p:ℝ)/reciprocalTilt u (l+(1-l)*s)-2)*s) :
    let v := l+(1-l)*s
    let J := reciprocalTilt u v
    let a := s*(1-((p:ℝ)/J-2)*s)
    let w := Tilt.maskMass (m := X.m) l
    a*(∑ t, w t*(∑ i : X.rest t, (Affinity.collision (X.extra ⟨t,i⟩) (X.core t)/J-1))) ≤
      (X.m:ℝ)*(Real.log ((1-v)/(1-u))+(η+Real.log (1+k*u^2)/2)) -
      (∑ t, w t*(completionShift p J (trueSites t) (X.C t) +
        (Real.log (Fintype.card X.d) - (X.core t).vonNeumann))) +
      2*q + (((p:ℝ)/J-1)*s^2 + a*(6*(p:ℝ)^2/q)/J) * (∑ t, w t*(Fintype.card (X.rest t):ℝ)) := by
  classical
  let v := l+(1-l)*s
  let J := reciprocalTilt u v
  let w := Tilt.maskMass (m := X.m) l
  let σ (t : X.Mask) := (MaskAction.conditionalChannel t X.U).output X.ρ
  let f (j : Fin X.m → ZMod p) := Finset.univ.filter (fun i => j i ≠ 0)
  have hmask (t : X.Mask) (j : Fin X.m → ZMod p) : ((σ t).matrix*X.W j).trace =
      (if ∀ i ∈ f j, t i = true then (X.ρ.matrix*X.W j).trace else 0) := by
    simpa only [σ, f, Finset.mem_filter,Finset.mem_univ,true_and] using
      MaskAction.conditional_coefficient X.U X.W X.conj t X.ρ.matrix j
  have hlv : l ≤ v := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl1.le) hs)
  have hv := hl.trans_le hlv
  have hv1 : v < 1 := by
    have h := mul_pos (sub_pos.mpr hl1) (show 0 < 1-s by linarith)
    dsimp [v]
    nlinarith only [h]
  have hJ : 0 < J := reciprocalTilt_pos hu hu1 hv hv1
  have hJ1 := reciprocalTilt_one_le hu hv1 (hul.trans hlv)
  let r := fun t => Fintype.card (X.rest t)
  let e := fun t => (Fintype.equivFin (X.rest t)).symm
  let δ (t : X.Mask) := completionShift p J (trueSites t) (X.C t)
  let E (t : X.Mask) := exteriorMoment X.U X.ρ (X.C t) (e t) (Fintype.card X.d) J s
  have epos (t : X.Mask) : 0 < E t := exteriorMoment_pos X.U X.ρ (X.C t) (e t)
    (by exact_mod_cast Fintype.card_pos) hJ hs (by linarith)
  have hw (t : X.Mask) : 0 < w t := Finset.prod_pos fun i _ => by cases t i <;> simp [hl,hl1]
  have hw1 : ∑ t : X.Mask, w t = 1 := by
    change (∑ t : X.Mask, ∏ i, if t i then l else 1-l) = 1
    rw [←Fintype.prod_sum (fun (_ : Fin X.m) (b : Bool) => if b then l else 1-l)]
    simp
  have hp : 0 < ∑ t, w t*(Real.exp (δ t)*E t) :=
    Finset.sum_pos (fun t _ => mul_pos (hw t) (mul_pos (Real.exp_pos _) (epos t))) Finset.univ_nonempty
  have comp := true_tilted_moment X.U X.mul_phase X.ρ X.C r e X.contains
    (Nat.cast_nonneg (Fintype.card X.d)) hJ1 hl.le hl1.le hs (by linarith)
  have H := (Real.log_le_log hp comp).trans
    (log_purity_upper X.W X.card X.orth X.ρ σ f hmask hu hu1 hv hv1 hrad)
  have raw := integrated_collision_upper X.U X.mul_phase X.ρ X.full_rank X.C r e w δ
    (fun t => (hw t).le) hw1 q hq (Fintype.card X.d) J s
    (by exact_mod_cast Fintype.card_pos) hJ hs hs' hslin H
  have eq (t : X.Mask) : (∑ j : Fin (r t),
      (Affinity.collision (X.extra ⟨t,e t j⟩) (X.core t)/J-1)) =
      ∑ j : X.rest t, (Affinity.collision (X.extra ⟨t,j⟩) (X.core t)/J-1) :=
    Equiv.sum_comp (e t) (fun j => Affinity.collision (X.extra ⟨t,j⟩) (X.core t)/J-1)
  change s*(1-((p:ℝ)/J-2)*s)*(∑ t,w t*(∑ j : Fin (r t),
    (Affinity.collision (X.extra ⟨t,e t j⟩) (X.core t)/J-1))) ≤ _ at raw
  simp_rw [eq] at raw
  exact raw

/-- The collision term is evaluated at the moving tilt J. At fixed s the
completion and pinching errors are explicit and dimension-independent. -/
theorem collision_mean (X : Block p) {q : ℕ} (hq : 0 < q) {u l s k K η δ : ℝ}
    (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) (hl : 0 < l) (hl1 : l < 1)
    (hK : K = 1+k*u) (hcontact : l = u*K/(1+k*u^2)) (hs : 0 < s) (hs' : s ≤ 1/2)
    (hrad : radialAt X k u η) (hsat : X.saturated k u l K δ)
    (hslin : 0 < 1-((p:ℝ)/reciprocalTilt u (l+(1-l)*s)-2)*s) :
    let J := reciprocalTilt u (l+(1-l)*s)
    let a := s*(1-((p:ℝ)/J-2)*s)
    X.mean l (fun i => Affinity.collision (X.extra i) (X.core i.1)/J-1) ≤
      (η+δ + Real.log ((p:ℝ)*J)*X.completionRate l + 2*q*(X.m:ℝ)⁻¹ +
        (((p:ℝ)/J-1)*s^2+a*(6*(p:ℝ)^2/q)/J)*(1-l-X.completionRate l))/a := by
  classical
  let v := l+(1-l)*s
  let J := reciprocalTilt u v
  let a := s*(1-((p:ℝ)/J-2)*s)
  let w := Tilt.maskMass (m := X.m) l
  let f (S : Finset (Fin X.m)) := Real.log (Fintype.card X.d)-(coreState X.U X.ρ S).vonNeumann
  let D := ∑ t, w t*(((X.C t).card-(trueSites t).card:ℕ):ℝ)
  let R := ∑ t, w t*(Fintype.card (X.rest t):ℝ)
  let G := ∑ t, w t*(∑ i : X.rest t, (Affinity.collision (X.extra ⟨t,i⟩) (X.core t)/J-1))
  let H := 1+k*u^2
  let err := ((p:ℝ)/J-1)*s^2+a*(6*(p:ℝ)^2/q)/J
  have huL : u ≤ l := by
    rw [hcontact,hK,le_div_iff₀ (show 0 < 1+k*u^2 by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg hk (sq_nonneg u)) (sub_nonneg.mpr hu1.le)]
  have hlv : l ≤ v := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl1.le) hs.le)
  have hv := hl.trans_le hlv
  have hv1 : v < 1 := by
    have h := mul_pos (sub_pos.mpr hl1) (show 0 < 1-s by linarith)
    dsimp [v]
    nlinarith only [h]
  have raw := integrated X hq hu hu1 hl hl1 huL hs.le hs' hrad hslin.le
  change a*G ≤ (X.m:ℝ)*(Real.log ((1-v)/(1-u))+(η+Real.log H/2))-
    (∑ t,w t*(completionShift p J (trueSites t) (X.C t)+f (X.C t)))+2*q+err*R at raw
  have hw (t : X.Mask) : 0 ≤ w t := Finset.prod_nonneg (fun i _ => by cases t i <;> simp [hl.le,hl1.le])
  have monotone (t : X.Mask) : f (trueSites t) ≤ f (X.C t) := by
    have h := (MaskLipschitz.nested X.U X.W X.card X.orth X.conj X.ρ (trueSites t) (X.C t) (X.contains t)).1
    change 0 ≤ (coreState X.U X.ρ (trueSites t)).vonNeumann - (coreState X.U X.ρ (X.C t)).vonNeumann at h
    dsimp only [f]
    linarith only [h]
  have coreSat : (X.m:ℝ)*(l*Real.log K-Real.log H/2-δ) ≤ ∑ t,w t*f (X.C t) :=
    hsat.trans (Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (monotone t) (hw t)))
  have split : (∑ t,w t*(completionShift p J (trueSites t) (X.C t)+f (X.C t))) =
      -((X.m:ℝ)*l)*Real.log J - Real.log ((p:ℝ)*J)*D + ∑ t,w t*f (X.C t) := by
    simp only [completionShift,D,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,neg_mul,mul_neg,
      Finset.sum_neg_distrib, ←mul_assoc,←Finset.sum_mul]
    rw [show (∑ t,w t*((trueSites t).card:ℝ)) = (X.m:ℝ)*l from mean_trueSites_card X.m l]
    ring
  rw [split] at raw
  have kl := tilt_kl hu hu1 hv hv1 hl hl1
  have bell := Contact.bellContact k u hk hu hu1
  dsimp only at bell
  rw [←hK,←hcontact] at bell
  have stat : Real.log ((1-v)/(1-u)) + l*Real.log J + Real.log H ≤ l*Real.log K := by
    change Real.log ((1-v)/(1-u)) + l*Real.log J = _ at kl
    dsimp only [H]
    linarith only [kl,bell,binaryKL_nonneg hl hl1 hv hv1]
  have hstat := mul_le_mul_of_nonneg_left stat (Nat.cast_nonneg X.m)
  have num : a*G ≤ (X.m:ℝ)*(η+δ)+Real.log ((p:ℝ)*J)*D+2*q+err*R := by
    nlinarith only [raw,coreSat,hstat]
  have hR : R/(X.m:ℝ) = 1-l-X.completionRate l := by
    have hr := X.mean_eq l (fun _ => 1)
    simp only [Block.mean,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hr
    rw [X.total_weight] at hr
    simpa only [R,mul_one,w] using hr.symm
  have hD : D/(X.m:ℝ) = X.completionRate l := rfl
  have hm := (Nat.cast_pos.mpr X.positive_size : (0:ℝ) < X.m)
  dsimp only
  rw [X.mean_eq]
  change G/(X.m:ℝ) ≤ (η+δ+Real.log ((p:ℝ)*J)*X.completionRate l+2*q*(X.m:ℝ)⁻¹+
    err*(1-l-X.completionRate l))/a
  rw [le_div_iff₀ (mul_pos hs hslin),←hR,←hD]
  calc
    G/(X.m:ℝ)*a = (a*G)/(X.m:ℝ) := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right num hm.le).trans_eq (by field_simp [hm.ne'])


/-- Error bound written so its dimension-dependent terms and its limit as
the sprinkling probability tends to zero are both continuous. -/
def major (p : ℕ) (K u l s : ℝ) (q : ℕ) (h c v : ℝ) : ℝ :=
  let J := reciprocalTilt u (l+(1-l)*s)
  let d := 1-((p:ℝ)/J-2)*s
  (J/K)*((h+Real.log ((p:ℝ)*J)*c+2*q*v)/(s*d) +
    (((p:ℝ)/J-1)*s/d+(6*(p:ℝ)^2/J)*(q:ℝ)⁻¹)*(1-l-c)) +
    (J/K-1)*(1-l-c)+(1-l)*(h/s+s/(l*(1-l)))+(Real.log p-Real.log K)*c

theorem finite_defect (X : Block p) {q : ℕ} (hq : 0 < q) {u l s k K η δ : ℝ}
    (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) (hl : 0 < l) (hl1 : l < 1)
    (hK : K = 1+k*u) (hcontact : l = u*K/(1+k*u^2)) (hs : 0 < s) (hsl : s < l) (hs' : s ≤ 1/2)
    (hrad : radialAt X k u η) (hsat : X.saturated k u l K δ)
    (hslin : 0 < 1-((p:ℝ)/reciprocalTilt u (l+(1-l)*s)-2)*s) :
    X.defect l K ≤ major p K u l s q (η+δ) (X.completionRate l) (X.m:ℝ)⁻¹ := by
  classical
  let v := l+(1-l)*s
  let J := reciprocalTilt u v
  let d := 1-((p:ℝ)/J-2)*s
  let w := Tilt.maskMass (m := X.m) l
  let c := X.completionRate l
  let G := X.mean l (fun i => Affinity.collision (X.extra i) (X.core i.1)/J-1)
  let B := X.mean l (fun i => Affinity.relativeEntropy (X.extra i) (X.core i.1)-Real.log K)
  have hv : 0 < v := hl.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl1.le) hs.le))
  have hv1 : v < 1 := by
    have h := mul_pos (sub_pos.mpr hl1) (show 0 < 1-s by linarith)
    dsimp [v]
    nlinarith only [h]
  have hJ : 0 < J := reciprocalTilt_pos hu hu1 hv hv1
  have hKpos : 0 < K := by rw [hK]; positivity
  have hscale : 0 ≤ J/K := (div_pos hJ hKpos).le
  have hd : 0 < d := hslin
  have lower :
      -(1-l)*((δ+η)/s + s/(l*(1-l))) - (Real.log p-Real.log K)*c ≤ B := by
    let r := fun t => Fintype.card (X.rest t)
    let e := fun t => (Fintype.equivFin (X.rest t)).symm
    have hin := hrad
    unfold radialAt at hin
    rw [add_comm η] at hin
    have hsatur := hsat
    unfold Block.saturated at hsatur
    rw [hK] at hsatur
    have raw := centered_divergence_lower X.positive_size X.U X.W X.card X.orth X.conj
      X.mul_phase X.ρ X.C r e X.contains hk hu hu1 (by rwa [←hK]) hs hsl hl1 hin hsatur
    dsimp only at raw
    rw [←hK] at raw
    let b := (fun i : X.Query => Affinity.relativeEntropy (X.extra i) (X.core i.1)-Real.log K)
    have eq (t : X.Mask) : (∑ j : Fin (r t), b ⟨t,e t j⟩) = ∑ j : X.rest t, b ⟨t,j⟩ :=
      Equiv.sum_comp (e t) (fun i => b ⟨t,i⟩)
    change _ ≤ (∑ t, w t*(∑ j : Fin (r t), b ⟨t,e t j⟩))/(X.m:ℝ) at raw
    simp_rw [eq] at raw
    rw [mul_div_assoc] at raw
    change _ ≤ X.mean l b
    rwa [X.mean_eq]
  have decomposition : X.defect l K = (J/K)*G+(J/K-1)*(1-l-c)-B := by
    change X.defect l K = (J/K)*G+(J/K-1)*(1-l-X.completionRate l)-B
    rw [←X.total_weight]
    simp only [Block.defect,G,B,Block.mean,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hJ.ne',hKpos.ne']
    ring
  have upper := collision_mean X hq hk hu hu1 hl hl1 hK hcontact hs hs' hrad hsat hslin
  have algebra (x y : ℝ) : (x+(((p:ℝ)/J-1)*s^2+(s*d)*(6*(p:ℝ)^2/q)/J)*y)/(s*d) =
      x/(s*d)+(((p:ℝ)/J-1)*s/d+(6*(p:ℝ)^2/J)*(q:ℝ)⁻¹)*y := by
    field_simp [hs.ne',hd.ne',hJ.ne',(Nat.cast_pos.mpr hq : (0:ℝ)<q).ne']
  change G ≤ ((η+δ+Real.log ((p:ℝ)*J)*c+2*q*(X.m:ℝ)⁻¹)+
    (((p:ℝ)/J-1)*s^2+(s*d)*(6*(p:ℝ)^2/q)/J)*(1-l-c))/(s*d) at upper
  rw [algebra] at upper
  have bound := mul_le_mul_of_nonneg_left upper hscale
  rw [decomposition]
  change _ ≤ (J/K)*(_ : ℝ)+(J/K-1)*(1-l-c)+(1-l)*((η+δ)/s+s/(l*(1-l)))+
    (Real.log p-Real.log K)*c
  rw [add_comm δ η] at lower
  linarith only [bound,lower]


private def step (j : ℕ) : ℝ := 1/((j:ℝ)+1)

private theorem step_pos (j : ℕ) : 0 < step j := by dsimp [step]; positivity

private theorem step_zero : Tendsto step atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- At zero sprinkling the moving reciprocal tilt returns to the contact
value. After removing the vanishing input terms, no division by s remains. -/
private theorem choose_parameters (p : ℕ) (K k u l ε : ℝ) (hk : 0 ≤ k)
    (hu : 0 < u) (hu1 : u < 1) (hl : 0 < l) (hl1 : l < 1)
    (hK : K = 1+k*u) (hc : l = u*K/(1+k*u^2)) (he : 0 < ε) :
    ∃ (q : ℕ) (s : ℝ), 0 < q ∧ 0 < s ∧ s < l ∧ s ≤ 1/2 ∧
      0 < 1-((p:ℝ)/reciprocalTilt u (l+(1-l)*s)-2)*s ∧ major p K u l s q 0 0 0 < ε := by
  let J (s : ℝ) := reciprocalTilt u (l+(1-l)*s)
  let d (s : ℝ) := 1-((p:ℝ)/J s-2)*s
  let f (s : ℝ) := (J s/K)*((((p:ℝ)/J s-1)*s/d s+(6*(p:ℝ)^2/J s)*s)*(1-l))+
    (J s/K-1)*(1-l)+(1-l)*(s/(l*(1-l)))
  have J0 : J 0 = K := by
    simp only [J,mul_zero,add_zero]
    rw [hc,hK]
    exact reciprocalTilt_contact k u hk hu hu1
  have hKpos : 0 < K := by rw [hK]; positivity
  have d0 : d 0 = 1 := by simp [d]
  have Jcont : ContinuousAt J 0 := by
    dsimp [J,reciprocalTilt]
    fun_prop (disch := simp [hu.ne',(sub_pos.mpr hl1).ne'])
  have dcont : ContinuousAt d 0 := by
    dsimp only [d]
    fun_prop (disch := simp [J0,hKpos.ne'])
  have fcont : ContinuousAt f 0 := by
    dsimp only [f]
    fun_prop (disch := simp [J0,hKpos.ne',d0])
  have f0 : f 0 = 0 := by simp [f,J0,hKpos.ne']
  have fd : Tendsto (fun i => d (step i)) atTop (nhds 1) := d0 ▸ dcont.tendsto.comp step_zero
  have ff : Tendsto (fun i => f (step i)) atTop (nhds 0) := f0 ▸ fcont.tendsto.comp step_zero
  have ev := (ff.eventually_lt_const he).and ((fd.eventually_const_lt (by norm_num : (0:ℝ)<1)).and
    ((step_zero.eventually_lt_const hl).and (step_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/2))))
  obtain ⟨j,hj⟩ := ev.exists
  refine ⟨j+1,step j,Nat.succ_pos _, step_pos _, hj.2.2.1,hj.2.2.2.le,hj.2.1,?_⟩
  apply lt_of_eq_of_lt _ hj.1
  have eq : (((j+1:ℕ):ℝ))⁻¹ = step j := by simp [step,one_div]
  simp only [major,zero_add,add_zero,mul_zero,sub_zero,zero_div,eq,f,J,d]

/-- The physical defect vanishes for independently chosen blocklengths
whenever the original one-weight moment bound and saturation hold. -/
theorem defect_vanish (X : ℕ → Block.{u} p) (K k u l : ℝ) (δ η : ℕ → ℝ)
    (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) (hK : K = 1+k*u) (hl : l=u*K/(1+k*u^2))
    (hl0 : 0 < l) (hl1 : l < 1) (hδ : Tendsto δ atTop (nhds 0)) (hη : Tendsto η atTop (nhds 0))
    (hm : Tendsto (fun n => ((X n).m:ℝ)⁻¹) atTop (nhds 0))
    (hc : Tendsto (fun n => (X n).completionRate l) atTop (nhds 0))
    (hrad : ∀ n, radialAt (X n) k u (η n)) (hsat : ∀ n, (X n).saturated k u l K (δ n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (X n).defect l K ≤ ε := by
  intro ε he
  obtain ⟨q,s,hq,hs,hsl,hs',hd,hr⟩ := choose_parameters p K k u l ε hk hu hu1 hl0 hl1 hK hl he
  have hh : Tendsto (fun n => η n+δ n) atTop (nhds 0) := by simpa only [add_zero] using hη.add hδ
  let f (x : ℝ × ℝ × ℝ) := major p K u l s q x.1 x.2.1 x.2.2
  have cont : Continuous f := by dsimp only [f,major]; fun_prop
  have hmaj := (cont.tendsto (0,0,0)).comp (hh.prodMk_nhds (hc.prodMk_nhds hm))
  filter_upwards [hmaj.eventually_lt_const hr] with n hn
  exact (finite_defect (X n) hq hk hu hu1 hl0 hl1 hK hl hs hsl hs' (hrad n) (hsat n) hd).trans hn.le

/-- A positive null sequence has a decreasing null majorant. -/
private theorem decreasing_majorant (f : ℕ → ℝ) (hf : Tendsto f atTop (nhds 0)) (hp : ∀ n, 0 < f n) :
    ∃ g : ℕ → ℝ, Antitone g ∧ Tendsto g atTop (nhds 0) ∧ ∀ n, f n ≤ g n := by
  let T := fun n => f '' Set.Ici n
  have ne (n : ℕ) : (T n).Nonempty := ⟨f n,n,le_refl n,rfl⟩
  have bd (n : ℕ) : BddAbove (T n) := hf.bddAbove_range.mono (Set.image_subset_range _ _)
  have le (n : ℕ) : f n ≤ sSup (T n) := le_csSup (bd n) ⟨n,le_refl n,rfl⟩
  refine ⟨fun n => sSup (T n),?_,?_,le⟩
  · intro n m hnm
    exact csSup_le_csSup (bd n) (ne m) (Set.image_mono (Set.Ici_subset_Ici.mpr hnm))
  · apply tendsto_order.2
    refine ⟨fun r hr => Eventually.of_forall (fun n => hr.trans ((hp n).trans_le (le n))),?_⟩
    intro r hr
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hf.eventually_lt_const (show 0 < r/2 by positivity))
    filter_upwards [eventually_ge_atTop n] with m hm
    apply lt_of_le_of_lt (csSup_le (ne m) ?_) (show r/2 < r by linarith)
    rintro _ ⟨j,hmj,rfl⟩
    exact (hn j (hm.trans hmj)).le

/-- The actual states, packing map, and enlarged-mask symmetries all occur in
the same theorem. Widths decrease to zero, with a single width per block. -/
theorem local_tests (X : ℕ → Block.{u} p) (K k u l : ℝ) (δ η : ℕ → ℝ)
    (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) (hK : K = 1+k*u) (hl : l=u*K/(1+k*u^2))
    (hl0 : 0 < l) (hl1 : l < 1) (hδ : Tendsto δ atTop (nhds 0)) (hη : Tendsto η atTop (nhds 0))
    (hm : Tendsto (fun n => ((X n).m:ℝ)⁻¹) atTop (nhds 0))
    (hc : Tendsto (fun n => (X n).completionRate l) atTop (nhds 0))
    (hrad : ∀ n, radialAt (X n) k u (η n)) (hsat : ∀ n, (X n).saturated k u l K (δ n)) :
    ∃ (ω : ℕ → ℝ) (P : ∀ n, (X n).Query → (X n).mat),
      Antitone ω ∧ Tendsto ω atTop (nhds 0) ∧ (∀ n, 0 < ω n) ∧
      (∀ n i, 0 ≤ P n i ∧ P n i ≤ 1 ∧
        ((X n).channel i.1).map (P n i) ≤ (K⁻¹ * Real.exp (ω n)) • (1 : (X n).mat) ∧
        ∀ y, Commute (P n i) (((X n).extendedChannel i).kraus y)) ∧
      Tendsto (fun n => (X n).mean l (fun i => 1-(((X n).extra i).matrix*P n i).trace.re)) atTop (nhds 0) := by
  let L := fun n => (X n).loss l K
  have hK1 : 1 ≤ K := by rw [hK]; linarith only [mul_nonneg hk hu.le]
  have hg := defect_vanish X K k u l δ η hk hu hu1 hK hl hl0 hl1 hδ hη hm hc hrad hsat
  have hloss : Tendsto L atTop (nhds 0) := by
    apply FineWindow.mean_loss_vanish atTop (fun n => (X n).Query) (fun n _ => (X n).d)
      (fun n => (X n).extra) (fun n i => (X n).core i.1) (fun n => (X n).weight l)
      (fun n => (X n).weight_nonneg l hl0.le hl1.le) (fun n => (X n).weight_le_one l hl0.le hl1.le)
      K (zero_lt_one.trans_le hK1) (fun _ _ => (p:ℝ)) (fun n => (X n).dominate)
    simpa only [Block.defect,Block.mean,mul_sub,Finset.sum_sub_distrib] using hg
  let v := fun n => Real.sqrt |L n|
  have hv : Tendsto v atTop (nhds 0) := by
    simpa only [abs_zero,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto |(0:ℝ)|).comp hloss.abs
  have hv0 (n : ℕ) : 0 ≤ v n := Real.sqrt_nonneg _
  obtain ⟨ω,ha,hω,hmajor⟩ := decreasing_majorant (fun n => v n+step n)
    (by simpa only [add_zero] using hv.add step_zero) (fun n => add_pos_of_nonneg_of_pos (hv0 n) (step_pos n))
  have hωp (n : ℕ) : 0 < ω n := (add_pos_of_nonneg_of_pos (hv0 n) (step_pos n)).trans_le (hmajor n)
  choose P hP hr using fun n => (X n).finite_tests K l (ω n) (n+1) hK1 hl0.le hl1.le (hωp n) (Nat.succ_pos n)
  refine ⟨ω,P,ha,hω,hωp,hP,?_⟩
  have bound (n : ℕ) : (2/ω n)*L n ≤ 2*v n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (hωp n)]
    have hvle : v n ≤ ω n := (le_add_of_nonneg_right (step_pos n).le).trans (hmajor n)
    have hv2 : v n ^ 2 = |L n| := Real.sq_sqrt (abs_nonneg _)
    nlinarith only [hv2,le_abs_self (L n),mul_le_mul_of_nonneg_left hvle (hv0 n)]
  apply squeeze_zero (f := fun n => (X n).mean l (fun i => 1-(((X n).extra i).matrix*P n i).trace.re))
    (g := fun n => 2*step n+2*v n)
  · intro n
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg ((X n).weight_nonneg l hl0.le hl1.le i)
    have h := Affinity.trace_mono _ ((X n).extra i).positive (hP n i).2.1
    simpa only [Matrix.mul_one,((X n).extra i).normalized,Complex.one_re,sub_nonneg] using h
  · intro n
    have eq : 2/((n+1:ℕ):ℝ) = 2*step n := by dsimp only [step]; push_cast; ring
    exact (hr n).trans (add_le_add eq.le (bound n))
  · simpa only [mul_zero,add_zero] using (step_zero.const_mul 2).add (hv.const_mul 2)



end Nonadditivity.NonadditiveSingleWeight
