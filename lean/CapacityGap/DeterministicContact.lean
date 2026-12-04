import CapacityGap.NonadditiveSingleWeightTests
import CapacityGap.RevisedEntropyScale

/-! A finite completed-mask estimate using the single-weight collision integral. -/
noncomputable section
namespace Nonadditivity.DeterministicContact
open NonadditiveSingleWeight QualitativeParameters

private theorem powers {P : ℝ} (hP : 1 ≤ P) (i j k : ℕ) (h : i+k ≤ j) :
    P^i * (P^j)⁻¹ ≤ (P^k)⁻¹ := by
  have pos : 0 < P := zero_lt_one.trans_le hP
  rw [← div_eq_mul_inv,le_inv_comm₀ (by positivity) (by positivity),inv_div,le_div_iff₀ (by positivity)]
  rw [← pow_add]
  exact pow_le_pow_right₀ hP (by omega)

/-- A finite defect bound for the actual masked states. Here s is the test
addition probability and c is the mean fraction of completed coordinates. -/
theorem finite_major {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 10^8 ≤ Q.L)
    {h c v : ℝ} (hh : h ≤ 2*((p:ℝ)^12)⁻¹)
    (hc : 0 ≤ c) (hc' : c ≤ ((p:ℝ)^64)⁻¹)
    (hv : v ≤ ((p:ℝ)^128)⁻¹) :
    let K := 1+Q.k*Q.u
    let s := ((p:ℝ)^6)⁻¹
    0 < 1-((p:ℝ)/reciprocalTilt Q.u (Q.l+(1-Q.l)*s)-2)*s ∧
    major p K Q.u Q.l s (p^12) h c v ≤ (spectralScale p ^ 98)⁻¹ := by
  intro K s
  let P : ℝ := p
  let l := Q.l
  let u := Q.u
  have ppos : 0 < P := by dsimp [P]; exact_mod_cast (Fact.out : p.Prime).pos
  have huge : 1000 ≤ P := by have := Q.L_eq; dsimp [P] at *; linarith [Real.log_le_sub_one_of_pos ppos]
  have pone : 1 ≤ P := by linarith
  have s0 : 0 < s := by dsimp [s]; positivity
  have psmall : P*s ≤ P⁻¹ := by simpa [P, s] using powers pone 1 6 1 (by decide)
  have invP : P⁻¹ ≤ 0.001 := by rw [inv_le_comm₀ ppos (by norm_num)]; norm_num; exact huge
  have ps : P*s ≤ 0.001 := psmall.trans invP
  have ss : s ≤ 0.001 := by nlinarith only [mul_le_mul_of_nonneg_right pone s0.le,ps]
  have sq : (P^12)⁻¹ = s^2 := by dsimp [s,P]; rw [inv_pow,← pow_mul]
  have l0 : (0.49:ℝ) ≤ l := Q.retention_lo
  have l1 : l ≤ 0.51 := Q.retention_hi
  have K1 : 1 ≤ K := by dsimp [K]; linarith only [mul_nonneg Q.kpos.le Q.u_pos.le]
  have root : 1 ≤ Q.root := by
    rw [Q.root_eq]
    exact_mod_cast (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos)
  have Kp : K ≤ P := by
    dsimp only [K]; rw [Q.ratio]; exact div_le_self ppos.le root
  let J := reciprocalTilt u (l+(1-l)*s)
  have atL : reciprocalTilt u l = K := by
    dsimp [K,u,l]; rw [Q.contact,reciprocalTilt_contact Q.k Q.u Q.kpos.le Q.u_pos Q.u_lt_one]
  have lv : 0 < l := by linarith
  have ul : 0 < u := Q.u_pos
  have u1 : u < 1 := Q.u_lt_one
  have fac : 1-(l+(1-l)*s) = (1-l)*(1-s) := by ring
  have ratio : J/K = (l+(1-l)*s)/(l*(1-s)) := by
    rw [← atL]
    dsimp only [J,reciprocalTilt]
    rw [fac]
    field_simp [ul.ne',lv.ne',show 1-s ≠ 0 by linarith,show 1-l ≠ 0 by linarith,show 1-u ≠ 0 by linarith]
  have denom : 0 < l*(1-s) := mul_pos lv (by linarith)
  have Jlo : 1 ≤ J/K := by rw [ratio,le_div_iff₀ denom]; linarith
  have Jhi : J/K ≤ 1+3*s := by
    rw [ratio,div_le_iff₀ denom]
    have near : 0.48 ≤ l*(1-s) := by
      have mul := mul_le_mul_of_nonneg_left (show s ≤ 0.01 by linarith) lv.le
      nlinarith only [l0,l1,mul]
    nlinarith only [mul_le_mul_of_nonneg_left near s0.le,s0]
  have K0 : 0 < K := by linarith
  have J1 : 1 ≤ J := K1.trans (by simpa using (le_div_iff₀ K0).mp Jlo)
  have J2 : J ≤ 2*P := ((div_le_iff₀ K0).mp (Jhi.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left Kp (by norm_num))
  have J0 : 0 < J := by linarith
  let d := 1-(P/J-2)*s
  have PJ := div_le_self ppos.le J1
  have dHalf : 1/2 ≤ d := by dsimp [d]; nlinarith only [mul_le_mul_of_nonneg_right PJ s0.le,ps,s0]
  have d0 : 0 < d := by linarith
  refine ⟨d0,?_⟩
  have hlog : Real.log (P*J) ≤ 2*P^2 := (Real.log_le_sub_one_of_pos (mul_pos ppos J0)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left J2 ppos.le])
  have comp : Real.log (P*J)*c ≤ 2*s^2 := by
    have pc := powers pone 2 64 12 (by decide)
    rw [sq] at pc
    nlinarith only [mul_le_mul_of_nonneg_right hlog hc,
      mul_le_mul_of_nonneg_left hc' (sq_nonneg P),pc]
  have nodes : (p^12 : ℝ)*v ≤ s^2 := by
    rw [← sq]
    exact (mul_le_mul_of_nonneg_left hv (pow_nonneg ppos.le _)).trans (powers pone 12 128 12 (by decide))
  have top : (h + Real.log (P*J)*c+2*((p^12:ℕ):ℝ)*v)/(s*d) ≤ 12*s := by
    apply (div_le_iff₀ (mul_pos s0 d0)).2
    push_cast
    change _ + 2*P^12*v ≤ _
    rw [show ((p:ℝ)^12)⁻¹ = s^2 from sq] at hh
    nlinarith only [hh,comp,nodes,mul_le_mul_of_nonneg_right dHalf (sq_nonneg s)]
  have first : (P/J-1)*s/d ≤ 2*(P*s) := by
    apply (div_le_iff₀ d0).2
    nlinarith only [mul_le_mul_of_nonneg_left dHalf (mul_nonneg ppos.le s0.le),mul_le_mul_of_nonneg_right PJ s0.le,s0]
  have qerr : (6*P^2/J)*(((p^12:ℕ):ℝ))⁻¹ ≤ 6*s := by
    push_cast
    have := div_le_self (by positivity : 0 ≤ 6*P^2) J1
    have bound := powers pone 2 12 6 (by decide)
    nlinarith only [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (P^12)⁻¹),bound]
  have cw : c ≤ 0.001 := by
    apply hc'.trans (le_trans _ invP)
    apply inv_anti₀ ppos
    exact (pow_one P).symm.le.trans (pow_le_pow_right₀ pone (by decide : 1 ≤ 64))
  have weight : 1-l-c ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have weighted := mul_le_mul_of_nonneg_right (add_le_add first qerr) weight.1
  have posUpper : 0 ≤ 2*(P*s)+6*s := by positivity
  have weighted' := mul_le_of_le_one_right posUpper weight.2
  have scaled := mul_le_mul_of_nonneg_left (add_le_add top (weighted.trans weighted'))
    (zero_le_one.trans Jlo)
  have scaled' := mul_le_mul_of_nonneg_right (Jhi.trans (by linarith : 1+3*s ≤ 2))
    (by positivity : 0 ≤ 12*s+(2*(P*s)+6*s))
  have shift := mul_le_mul_of_nonneg_right (show J/K-1 ≤ 3*s by linarith) weight.1
  have shift' := mul_le_of_le_one_right (by positivity : 0 ≤ 3*s) weight.2
  have frac : h/s ≤ 2*s := by
    apply (div_le_iff₀ s0).2
    change h ≤ 2*(P^12)⁻¹ at hh
    rw [sq] at hh
    nlinarith only [hh]
  have ld : 0.2 ≤ l*(1-l) := by
    nlinarith only [mul_nonneg (show 0 ≤ l - 0.49 by linarith) (show 0 ≤ 0.51-l by linarith)]
  have inc : s/(l*(1-l)) ≤ 5*s := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) ld)).2
    nlinarith only [mul_le_mul_of_nonneg_left ld s0.le]
  have slope := mul_le_mul_of_nonneg_left (add_le_add frac inc) (show 0 ≤ 1-l by linarith)
  have slope' := mul_le_of_le_one_left (by positivity : 0 ≤ 2*s+5*s) (by linarith : 1-l ≤ 1)
  have cr : (Real.log P - Real.log K)*c ≤ s := by
    have logP : Real.log P-Real.log K ≤ P := by linarith [Real.log_le_sub_one_of_pos ppos, Real.log_nonneg K1]
    apply (mul_le_mul_of_nonneg_right logP hc).trans
    exact (mul_le_mul_of_nonneg_left hc' ppos.le).trans (by simpa only [pow_one] using powers pone 1 64 6 (by decide))
  change J/K*(_+_*_)+(J/K-1)*(1-l-c)+(1-l)*(h/s+s/(l*(1-l)))+(Real.log P-Real.log K)*c ≤ _
  let a := spectralScale p
  have large : 1000 ≤ a := scale_large (Q.L_eq ▸ big)
  have a0 : 0 < a := scale_pos p
  have pow20 : a^20 = P := scale_pow (Fact.out : p.Prime).pos
  have budget : 47*s+4*(P*s) ≤ (a^98)⁻¹ := by
    have ar : 5 ≤ a^2 := by nlinarith only [large, sq_nonneg (a-3)]
    have bound : 47+4*P ≤ 5*P := by linarith only [huge]
    have cut : s = (P^6)⁻¹ := rfl
    rw [cut, show 47*(P^6)⁻¹+4*(P*(P^6)⁻¹) = (47+4*P)*(P^6)⁻¹ by ring]
    apply (mul_le_mul_of_nonneg_right bound (by positivity)).trans
    rw [←pow20]
    field_simp
    exact ar
  linarith only [scaled,scaled',shift,shift',slope,slope',cr,budget]

end Nonadditivity.DeterministicContact
