import CapacityGap.CatalogueWideWidths
import CapacityGap.QueryRejectionBound
import CapacityGap.SMContactRates

/-! Numerical margins in the finite heterogeneous trial at the S16 width.
The logarithms of probabilities in exponents are natural. The rate, word
entropy, memory information, and row penalties in the conclusions are in bits. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

private theorem inverse_bounds (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    let v := Q.L⁻¹
    1/Real.sqrt (p:ℝ) ≤ v^4 ∧ 1/Real.sqrt (m:ℝ) ≤ v^4 ∧
    sharpShortfall p ≤ v^4 ∧ ((10^6*Q.L)^4)⁻¹ ≤ v^4 := by
  intro v
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 1 ≤ Q.L := by linarith only [big]
  have bigp : 336 ≤ Real.log (p:ℝ) := Q.L_eq ▸ big
  have scale := wide_sqrt_dominates_log hp bigp
  rw [←Q.L_eq] at scale
  have base := (pow_le_pow_right₀ lp (by decide : 4≤20)).trans scale
  have inv : 1/Real.sqrt (p:ℝ) ≤ v^4 := by
    rw [one_div,show v^4=(Q.L^4)⁻¹ by simp [v]]
    exact inv_anti₀ (pow_pos (by linarith) _) base
  have pm := (wide_width_scale bigp width).2.1
  refine ⟨inv, (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp)
    (Real.sqrt_le_sqrt (by exact_mod_cast pm))).trans inv, ?_, ?_⟩
  · apply le_trans _ inv
    rw [sharpShortfall,one_div,←Q.L_eq]
    exact inv_anti₀ (Real.sqrt_pos.mpr hp) (le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_pow₀ (show (1:ℝ) ≤ 10^6*Q.L by linarith only [lp])))
  · rw [show v^4=(Q.L^4)⁻¹ by simp [v]]
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) (by linarith only [lp]) _)

/-- The scalar budgets for an actual completed mask, in the order used by
the word, translated-query, and retained-register estimates in Lemma S17. -/
theorem current_trial_budget (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    let t := 15/Q.L
    let r := 1/Real.sqrt (m:ℝ)
    let θ := (1-Q.l)*t
    let x := ((10^6*Q.L)^4)⁻¹
    let W := Q.theta/Real.log 2
    let ellB := Q.L/Real.log 2
    let s := sharpShortfall p
    0.47 < (1-t)*(1-Q.l-r) ∧
    5.40 ≤ θ*(W-2*x)-r*ellB ∧
    0 < θ-t*r ∧
    (11.68*θ^2+s+2*θ*x+(ellB+t*W)*r)/(θ-t*r) ≤ 6*t ∧
    Real.logb 2 2.03 + r*ellB+2*s ≤ 1.03 ∧
    1.07*t*W*((1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p)/2) ≤ 0.985 := by
  intro t r θ x W ellB s
  let v := Q.L⁻¹
  have lp : 0 < Q.L := by linarith only [big]
  have vp : 0 < v := inv_pos.mpr lp
  have tiny : v ≤ 1/336 := by
    dsimp [v]; rw [inv_le_comm₀ lp (by norm_num)]; norm_num; linarith only [big]
  have one : v ≤ 1 := by linarith
  have shrink {a b : ℕ} (h : a≤b) : v^b ≤ v^a := pow_le_pow_of_le_one vp.le one h
  have v4 := (shrink (by decide : 1≤4)).trans_eq (pow_one _)
  have v2 := (shrink (by decide : 1≤2)).trans_eq (pow_one _)
  obtain ⟨rp,rm,sp,xp⟩ := inverse_bounds Q big width
  change 1 / Real.sqrt p ≤ v^4 at rp
  change r ≤ v^4 at rm
  change s ≤ v^4 at sp
  change x ≤ v^4 at xp
  have r0 : 0 ≤ r := by dsimp [r]; positivity
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have lo := (SMContactRates.retention_half (p:=p) (Fact.out : p.Prime).one_lt)
  dsimp only at lo
  rw [←Q.root_eq,←Q.l_eq] at lo
  have hh := QualitativeParameters.retention_current Q big
  have half : 1-Q.l ≤ 0.5 := by linarith only [lo]
  have tl : t*Q.L = 15 := div_mul_cancel₀ 15 lp.ne'
  have tv : t = 15*v := by rfl
  have tp : 0 < t := div_pos (by norm_num) lp
  have ts : t ≤ 15/336 := by rw [tv]; linarith only [tiny]
  have θlo : 0.4999*t ≤ θ := mul_le_mul_of_nonneg_right hh tp.le
  have θhi : θ ≤ 0.5*t := mul_le_mul_of_nonneg_right half tp.le
  have θp : 0 ≤ θ := (by positivity : (0:ℝ)≤0.4999*t).trans θlo
  let L₂ := Real.log 2
  have l2lo : 0.69 < L₂ := by dsimp [L₂]; linarith only [Real.log_two_gt_d9]
  have l2hi : L₂ < 0.6932 := by dsimp [L₂]; linarith only [Real.log_two_lt_d9]
  have l2p : 0 < L₂ := by linarith
  have ell : 0 ≤ ellB := div_nonneg lp.le l2p.le
  have win : 0 ≤ W := div_nonneg (by linarith only [lp,Q.rate]) l2p.le
  have Wle : W ≤ ellB := by
    apply div_le_div_of_nonneg_right _ l2p.le
    rw [Q.theta_eq,Q.L_eq]
    have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
    have k1 : 1 ≤ Q.root := by rw [Q.root_eq]; exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
    exact Real.log_le_log (div_pos pp Q.root_pos) (div_le_self pp.le k1)
  have unit : v*Q.L = 1 := inv_mul_cancel₀ lp.ne'
  have rL : r*Q.L ≤ v^3 := by
    calc
      _ ≤ v^4*Q.L := mul_le_mul_of_nonneg_right rm lp.le
      _ = v^3 := by calc
        _ = v^3*(v*Q.L) := by ring
        _ = _ := by rw [unit,mul_one]
  have rB : r*ellB ≤ 2*v^3 := by
    change r*(Q.L/L₂) ≤ _
    rw [← mul_div_assoc,div_le_iff₀ l2p]
    nlinarith only [rL,mul_nonneg (by positivity : 0 ≤ v^3) (show 0 ≤ 2*L₂-1 by linarith)]
  have sumR : (ellB+t*W)*r ≤ 4*v^3 := by
    have tw := (mul_le_mul_of_nonneg_right (show t≤1 by linarith) win).trans_eq (one_mul _)
    nlinarith only [rB,mul_le_mul_of_nonneg_right (tw.trans Wle) r0]
  have prodθ : 3.74925/L₂ ≤ θ*W := by
    change 3.74925/L₂ ≤ θ*(Q.theta/L₂)
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right l2p]
    have rate := mul_le_mul θlo Q.rate (by linarith : 0 ≤ Q.L/2) θp
    nlinarith only [rate,tl]
  have den : 0.499*t < θ-t*r := by
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    have rb := rm.trans (shrink (by decide : 2≤4))
    nlinarith only [θlo,tp,mul_lt_mul_of_pos_left (show r < 0.0008 by nlinarith only [vv, rb]) tp]
  have costX : 2*θ*x ≤ 2*v^3 := by
    have oneθ : θ ≤ 1 := by linarith only [θhi,ts]
    nlinarith only [mul_le_mul_of_nonneg_right oneθ x0,xp.trans (shrink (by decide : 3≤4))]
  have normθ := pow_le_pow_left₀ θp θhi 2
  have origin : 0.47 < (1-t)*(1-Q.l-r) := by
    have a : 0.496 ≤ 1-Q.l-r := by linarith only [hh,(rm.trans v4).trans tiny]
    have q := mul_le_mul (b:=1-t) (d:=1-Q.l-r) (show 0.954≤1-t by linarith) a
      (by norm_num : (0:ℝ)≤0.496) (by linarith : 0 ≤ 1-t)
    linarith only [q]
  refine ⟨origin, ?_, lt_trans (by positivity) den, (div_le_iff₀ (lt_trans (by positivity) den)).mpr ?_,
    ?_, ?_⟩
  · have base : 5.408 ≤ 3.74925/L₂ := (le_div_iff₀ l2p).mpr (by linarith only [l2hi])
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    nlinarith only [base.trans prodθ,costX,rB,shrink (by decide : 2≤3),vv]
  · have small := sp.trans (shrink (by decide : 3≤4))
    have d := mul_le_mul_of_nonneg_left den.le (show 0≤6*t by positivity)
    have cubic := mul_le_mul_of_nonneg_right tiny (sq_nonneg v)
    rw [tv] at normθ d sumR ⊢
    nlinarith only [d,normθ,small,costX,sumR,cubic,sq_nonneg v]
  · have logbound : Real.logb 2 2.03 ≤ 1.022 := by
      rw [Real.logb,show (2.03:ℝ)=2*1.015 by norm_num,Real.log_mul (by norm_num) (by norm_num),
        div_le_iff₀ (Real.log_pos one_lt_two)]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.015),Real.log_two_gt_d9]
    have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    nlinarith only [logbound,rB,shrink (by decide : 2≤3),sp.trans (shrink (by decide : 2≤4)),vv]
  · have vv := mul_le_mul tiny tiny vp.le (by norm_num)
    have vsmall : v^2 ≤ 0.00001 := by nlinarith only [vv]
    have vfour := mul_le_mul vsmall vsmall (sq_nonneg v) (by norm_num)
    have Wcurrent := div_le_div_of_nonneg_right (QualitativeParameters.theta_current Q big) l2p.le
    have factor := mul_le_mul_of_nonneg_left Wcurrent tp.le
    have scale : t*W ≤ 0.501*15/Real.log 2 := factor.trans_eq (by
      dsimp only [L₂]; rw [←mul_div_assoc]; congr 1; linarith only [tl])
    have bound := query_rejection_cost ts (mul_nonneg tp.le win) scale
      (e:=27/10^6+5/Real.sqrt p) (by
        nlinarith only [rp,vfour,show 5/Real.sqrt (p:ℝ)=5*(1/Real.sqrt p) by ring])
    convert bound using 1
    ring

/-- At c=p the cost of translating the test is logarithmic in p. The
hypothesis is the Gibbs estimate averaged under the normalized query law. -/
theorem current_translated_error (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    {meanD old err : ℝ} (hD : meanD ≤ Q.theta/Real.log 2 + 6*(15/Q.L))
    (ho : old ≤ 13/(10^6*Q.L))
    (shift : Real.exp (-Real.log 2*meanD-2*Real.log (1+p)*old) -
      (1+2*(p:ℝ))/(p:ℝ)^2 ≤ (Q.root/p)*(1-err)) :
    err ≤ 1-(2:ℝ)^(-6*(15/Q.L))+27/10^6+5/Real.sqrt p := by
  let t := 15/Q.L
  let accept := (2:ℝ)^(-6*t)
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have lp : 0 < Q.L := by linarith only [big]
  have l2 := Real.log_pos one_lt_two
  have logBound : Real.log (1+(p:ℝ)) ≤ Q.L+1 := by
    calc
      _ ≤ Real.log (2*(p:ℝ)) := Real.log_le_log (by positivity) (by linarith only [p1])
      _ ≤ _ := by rw [Real.log_mul (by norm_num) pp.ne',←Q.L_eq]; linarith only [Real.log_two_lt_d9]
  have cost : 2*Real.log (1+(p:ℝ))*old ≤ 27/10^6 := by
    apply (mul_le_mul_of_nonneg_left ho (mul_nonneg (by norm_num)
      (Real.log_nonneg (by linarith only [p1])))).trans
    rw [mul_div_assoc',div_le_iff₀ (by positivity : 0 < (10^6:ℝ)*Q.L)]
    linarith only [logBound,big]
  have atMost : accept ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-6:ℝ)≤0) (div_nonneg (by norm_num) lp.le))
  have damp : accept-27/10^6 ≤ accept*Real.exp (-(27/10^6)) := by
    have z := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(27/10^6))) (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (-6*t))
    dsimp only [accept] at *
    linarith only [z,atMost]
  have expBound : Real.exp (-Q.theta)*(accept-27/10^6) ≤
      Real.exp (-Real.log 2*meanD - 2*Real.log (1+(p:ℝ))*old) := by
    apply (mul_le_mul_of_nonneg_left damp (Real.exp_pos _).le).trans
    rw [show accept = Real.exp (Real.log 2*(-6*t)) from Real.rpow_def_of_pos (by norm_num) _,
      ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    have mean := mul_le_mul_of_nonneg_left hD l2.le
    rw [mul_add,show Real.log 2*(Q.theta/Real.log 2)=Q.theta by field_simp] at mean
    dsimp only [t]; linarith only [mean,cost,show Real.log 2 * (-6*(15/Q.L)) = -(Real.log 2*(6*(15/Q.L))) by ring]
  have ratio : Real.exp (-Q.theta)=Q.root/(p:ℝ) := by
    rw [Q.theta_eq,Real.exp_neg,Real.exp_log (div_pos pp Q.root_pos),inv_div]
  rw [ratio] at expBound
  have lower := (sub_le_sub_right expBound _).trans shift
  have rootEq : Real.sqrt p < Q.root+1 := by
    apply (Real.sqrt_lt (Nat.cast_nonneg p) (by linarith only [Q.root_pos])).mpr
    rw [Q.root_eq]; exact_mod_cast Nat.lt_succ_sqrt' p
  have ppBig : 100 ≤ (p:ℝ) := by
    rw [Q.L_eq] at big; linarith only [big,Real.log_le_sub_one_of_pos pp]
  have rootBig : 10 ≤ Real.sqrt (p:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [ppBig])
  have charge : (1+2*(p:ℝ))/(p:ℝ)^2 ≤ (Q.root/p)*(5/Real.sqrt p) := by
    have rp := Real.sqrt_pos.mpr pp
    have three : (1+2*(p:ℝ))/(p:ℝ)^2 ≤ 3/(p:ℝ) := by
      rw [div_le_div_iff₀ (pow_pos pp 2) pp]
      nlinarith only [mul_nonneg pp.le (sub_nonneg.mpr p1)]
    apply three.trans
    rw [div_mul_div_comm,div_le_div_iff₀ pp (mul_pos pp rp)]
    nlinarith only [mul_lt_mul_of_pos_left rootEq pp,
      mul_le_mul_of_nonneg_left rootBig pp.le,pp]
  apply (mul_le_mul_iff_of_pos_left (div_pos Q.root_pos pp)).mp
  change Q.root/(p:ℝ)*err ≤ Q.root/p*(1-accept+27/10^6+5/Real.sqrt p)
  nlinarith only [lower,charge]

end Nonadditivity.DeterministicCatalogue
