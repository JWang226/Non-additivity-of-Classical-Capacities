import Mathlib.Analysis.SpecialFunctions.Log.Base
import CapacityGap.DeterministicContact
import CapacityGap.SMPhysicalRowsAcceptance
import CapacityGap.SMPhysicalRowsBudget

/-! Bit-valued bounds on the word and retained memory of the actual trial,
together with its finite rejection budget. -/
noncomputable section
namespace Nonadditivity.DeterministicContact
open QualitativeParameters SMPhysicalRows

theorem trial_bounds {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 10^8 ≤ Q.L)
    {r old δ η : ℝ} (hr : 0 ≤ r) (hr' : r ≤ ((p:ℝ)^2048)⁻¹)
    (hold : old ≤ 2*((p:ℝ)^15)⁻¹) (hd : δ ≤ 2*((p:ℝ)^128)⁻¹)
    (hδη : δ+η ≤ 2*((p:ℝ)^128)⁻¹) :
    let t := 15/Q.L
    let z := ((p:ℝ)^64)⁻¹
    5.29 ≤ wordBound Q.l t Q.theta Q.L δ η r z / Real.log 2 ∧
    ShortfallBudget.memoryBound Q.l Q.theta Q.L (Real.log (1+Q.k*Q.u^2)) δ r / Real.log 2 ≤
      Real.logb 2 2.03 + 0.008 ∧
    rejectionBound Q.theta (centerBound Q.l t Q.theta Q.L δ η r z) old ≤ 11*t := by
  intro t z
  let P : ℝ := p
  have pp : 0 < P := by dsimp [P]; exact_mod_cast (Fact.out : p.Prime).pos
  have Lp : Q.L ≤ P := by rw [Q.L_eq]; linarith [Real.log_le_sub_one_of_pos pp]
  have huge : 10^8 ≤ P := big.trans Lp
  have P1 : 1 ≤ P := by linarith
  have Lpos : 0 < Q.L := by linarith
  have tpos : 0 < t := div_pos (by norm_num) Lpos
  have tL : t*Q.L=15 := div_mul_cancel₀ _ Lpos.ne'
  have tlow : P⁻¹ ≤ t := by
    change P⁻¹ ≤ 15/Q.L
    rw [le_div_iff₀ Lpos,inv_mul_eq_div]
    exact (div_le_one pp |>.mpr Lp).trans (by norm_num)
  have tiny : t ≤ 0.000001 := by dsimp [t]; rw [div_le_iff₀ Lpos]; linarith only [big]
  have z0 : 0 < z := by dsimp [z]; positivity
  have invPow (a : ℕ) (ha : 1 ≤ a) : (P^a)⁻¹ ≤ P⁻¹ :=
    inv_anti₀ pp ((pow_one P).symm.le.trans (pow_le_pow_right₀ P1 ha))
  have zap : z ≤ t := (invPow _ (by decide)).trans tlow
  have sq : (P^128)⁻¹ = z^2 := by dsimp [P,z]; rw [inv_pow,← pow_mul]
  have llo := Q.retention_lo
  have lhi := Q.retention_hi
  have lpos : 0 < Q.l := by linarith
  have lr : 0.2 ≤ Q.l*(1-Q.l) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr llo) (sub_nonneg.mpr lhi)]
  have slope : slopeError Q.l δ η z ≤ 7*z := by
    have a : (δ+η)/z ≤ 2*z := by
      apply (div_le_iff₀ z0).2
      change δ+η ≤ 2*(P^128)⁻¹ at hδη
      rw [sq] at hδη
      nlinarith only [hδη]
    have b : z/(Q.l*(1-Q.l)) ≤ 5*z := by
      apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) lr)).2
      nlinarith only [mul_le_mul_of_nonneg_left lr z0.le]
    unfold slopeError; linarith only [a,b]
  have red (i k : ℕ) (h : i+1 ≤ k) : P^i * (P^k)⁻¹ ≤ P⁻¹ := by
    apply (le_inv_comm₀ (by positivity) pp).2
    rw [mul_inv,inv_inv,← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_succ']
    exact pow_le_pow_right₀ P1 h
  have cL : r*Q.L ≤ t := by
    apply (mul_le_mul hr' Lp Lpos.le (inv_nonneg.mpr (pow_nonneg pp.le _))).trans
    exact le_trans (by simpa [mul_comm] using red 1 2048 (by decide)) tlow
  have w : (1-Q.l)*t ≤ 1 := mul_le_one₀ (by linarith) tpos.le (by linarith)
  have word : 3.675 ≤ (1-Q.l)*t*Q.theta := by
    have g := mul_le_mul_of_nonneg_left Q.rate (mul_nonneg (show 0 ≤ 1-Q.l by linarith) tpos.le)
    have s := mul_le_mul_of_nonneg_right (show (0.49:ℝ) ≤ 1-Q.l by linarith) (show 0 ≤ t*Q.L by positivity)
    nlinarith only [g,s,tL]
  have S := mul_le_mul_of_nonneg_left slope (mul_nonneg (show 0≤1-Q.l by linarith) tpos.le)
  have S' := mul_le_of_le_one_left (by positivity : 0 ≤ 7*z) w
  have log2 := Real.log_pos one_lt_two
  constructor
  · apply (le_div_iff₀ log2).2
    unfold wordBound
    nlinarith only [S,S',cL,word,zap,tiny,Real.log_two_lt_d9]
  have kpos : 0 < 1+Q.k*Q.u^2 := by have := Q.kpos; positivity
  have D := Real.log_le_log kpos (show 1+Q.k*Q.u^2 ≤ 2.03 by linarith only [Q.moment_weight])
  have memory := mul_nonpos_of_nonneg_of_nonpos lpos.le (show Q.L-2*Q.theta ≤ 0 by linarith only [Q.rate])
  have del := hd.trans (mul_le_mul_of_nonneg_left ((invPow 128 (by decide)).trans tlow) (by norm_num : (0:ℝ) ≤ 2))
  constructor
  · unfold ShortfallBudget.memoryBound Real.logb
    rw [div_add',div_le_div_iff_of_pos_right log2] <;> try exact log2.ne'
    linarith only [D,memory,del,cL,tiny,Real.log_two_gt_d9]
  have root : 1 ≤ Q.root := by rw [Q.root_eq]; exact_mod_cast (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos)
  have kp : Real.exp Q.theta ≤ P := by rw [Q.theta_eq,Real.exp_log (div_pos pp Q.root_pos)]; exact div_le_self pp.le root
  have θp : Q.theta ≤ P := by linarith only [Real.add_one_le_exp Q.theta,kp]
  have it : 1/t ≤ P := by
    rw [one_div]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr pp) tlow
  have sub1 : (δ+η)/t ≤ 2*t := by
    have h := mul_le_mul hδη it (by positivity : 0 ≤ 1/t) (by positivity : 0 ≤ 2*((p:ℝ)^128)⁻¹)
    rw [div_eq_mul_one_div]
    apply h.trans
    linarith only [show (P^128)⁻¹*P ≤ t by simpa [mul_comm] using (red 1 128 (by decide)).trans tlow]
  have pc : r*(Q.L/t+Q.theta) ≤ 2*t := by
    have tmp : Q.L/t ≤ P^2 := by rw [div_eq_mul_one_div,pow_two]; gcongr
    have a := (mul_le_mul_of_nonneg_left (add_le_add tmp θp) hr).trans
      (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ P^2+P))
    nlinarith only [a,(red 2 2048 (by decide)).trans tlow,
      show P*(P^2048)⁻¹ ≤ t by simpa only [pow_one] using (red 1 2048 (by decide)).trans tlow]
  have ratio : 4*(1-Q.l)*t/Q.l ≤ 5*t := by
    apply (div_le_iff₀ lpos).2
    nlinarith only [mul_le_mul_of_nonneg_right llo tpos.le,tpos]
  have betterZ : 7*z ≤ t := by
    have a : P*z ≤ t := by simpa only [pow_one] using (red 1 64 (by decide)).trans tlow
    nlinarith only [mul_le_mul_of_nonneg_right huge z0.le,a,z0]
  have cost := (mul_le_mul_of_nonneg_left (slope.trans betterZ) (by linarith : 0 ≤ 1-Q.l)).trans
    (mul_le_of_le_one_left tpos.le (by linarith : 1-Q.l ≤ 1))
  have center : centerBound Q.l t Q.theta Q.L δ η r z ≤ 10*t := by
    unfold centerBound
    apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add cost ratio) sub1) pc)
      (show 0 ≤ 1-t by linarith)).trans
    nlinarith only [sq_nonneg t,tpos]
  have sqold : Real.sqrt old ≤ (P^3)⁻¹ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    apply hold.trans
    rw [inv_pow,← pow_mul,show (15:ℕ)=(3*2)+9 by decide,pow_add,mul_inv]
    have two : (2:ℝ) ≤ P^9 := (by linarith : 2 ≤ P).trans ((pow_one P).symm.le.trans
      (pow_le_pow_right₀ P1 (by decide : 1 ≤ 9)))
    have w9 : 2/P^9 ≤ 1 := (div_le_one (pow_pos pp 9)).mpr two
    rw [div_eq_mul_inv] at w9
    exact (by convert mul_le_mul_of_nonneg_right w9 (inv_nonneg.mpr (pow_nonneg pp.le (3*2))) using 1 <;> ring)
  have gent : 4*Real.exp Q.theta*Real.sqrt old ≤ t := by
    have a := mul_le_mul kp sqold (Real.sqrt_nonneg _) pp.le
    have sup := (red 2 3 (by decide)).trans tlow
    have room := mul_le_mul_of_nonneg_right (show 4*P ≤ P^2 by nlinarith only [huge,sq_nonneg (P-4)])
      (inv_nonneg.mpr (pow_nonneg pp.le 3))
    nlinarith only [a,sup,room]
  unfold rejectionBound
  linarith only [center,gent,Real.add_one_le_exp (-(centerBound Q.l t Q.theta Q.L δ η r z))]

end Nonadditivity.DeterministicContact
