import CapacityGap.QualitativeParameters
import CapacityGap.SMContactRates

/-! Contact parameters for the range of primes in the revised Letter. -/
noncomputable section
namespace Nonadditivity.QualitativeParameters

/-- The inequalities defining Bounds already follow once the interval contains
at least 1000 elements. The exponential estimate gives this at log p ≥ 336. -/
theorem wide_bounds (p : ℕ) (big : 336 ≤ Real.log (p:ℝ)) : Nonempty (Bounds p) := by
  let P : ℝ := p
  let h : ℝ := Nat.sqrt p
  let k := P-1
  let u := (P-h)/(h*(P-1))
  let l := (P-h)/(P+h^2-2*h)
  have ppos : 0<P := by
    dsimp [P]; by_contra! z
    have eq := le_antisymm z (Nat.cast_nonneg p (α:=ℝ))
    simp [eq] at big
    norm_num at big
  change 336 ≤ Real.log P at big
  have pbig : 10^8 ≤ P := by
    have logpos : 0 ≤ Real.log P := by linarith only [big]
    have expo := Real.pow_div_factorial_le_exp (Real.log P) logpos 5
    rw [Real.exp_log ppos] at expo
    norm_num [Nat.factorial] at expo
    nlinarith only [expo, pow_le_pow_left₀ (by norm_num : 0 ≤ (336:ℝ)) big 5]
  have upper : h^2 ≤ P := by dsimp [h,P]; exact_mod_cast Nat.sqrt_le' p
  have lower : P < (h+1)^2 := by dsimp [h,P]; exact_mod_cast Nat.lt_succ_sqrt' p
  have hn : 0≤h := Nat.cast_nonneg _
  have hlarge : 1000≤h := by
    by_contra! hh
    nlinarith only [pbig,lower,mul_pos (by linarith : 0<1000-h) (by linarith : 0<1002+h)]
  have hpos : 0<h := by linarith
  have kpos : 0<k := by dsimp [k]; linarith
  have hlt : h<P := by nlinarith only [upper,mul_pos hpos (by linarith : 0<h-1)]
  have denom : 0 < P+h^2-2*h := by nlinarith only [hlt,mul_pos hpos (by linarith : 0<h-1)]
  have du : 0<h*(P-1) := mul_pos hpos kpos
  have hu : 0<u := div_pos (sub_pos.mpr hlt) du
  have hu1 : u<1 := by apply (div_lt_one du).mpr; nlinarith only [mul_pos ppos (by linarith : 0<h-1)]
  have c : l=u*(1+k*u)/(1+k*u^2) := by
    apply (eq_div_iff (show 1+k*u^2≠0 from (by positivity : 0<1+k*u^2).ne')).2
    dsimp only [l]
    rw [div_mul_eq_mul_div,div_eq_iff denom.ne']
    dsimp only [u,k]
    field_simp [hpos.ne', show P - 1 ≠ 0 from kpos.ne']
    ring
  have ratio : 1+k*u=P/h := by
    have eq : u*(h*k)=P-h := div_mul_cancel₀ _ du.ne'
    apply (eq_div_iff hpos.ne').2
    nlinarith only [eq]
  have hl : 0.49≤l := by apply (le_div_iff₀ denom).mpr; nlinarith only [upper,hlt]
  have hhigh : l≤0.51 := by
    apply (div_le_iff₀ denom).mpr
    nlinarith only [lower,hlarge,mul_nonneg (by linarith : 0≤h-1000) hpos.le]
  have log := Real.log_le_log (pow_pos hpos 2) upper
  rw [Real.log_pow] at log
  norm_num at log
  have θ : Real.log P/2 ≤ Real.log (P/h) := by rw [Real.log_div ppos.ne' hpos.ne']; linarith
  have small : k*u^2 ≤ 1.02 := by
    have first : u≤1/h := by
      apply (div_le_div_iff₀ du hpos).mpr
      nlinarith only [mul_nonneg hpos.le (by linarith : 0≤h-1)]
    have sq := pow_le_pow_left₀ hu.le first 2
    have second : k*(1/h)^2 ≤ 1.02 := by
      rw [div_pow,one_pow,← mul_div_assoc, mul_one]
      apply (div_le_iff₀ (pow_pos hpos 2)).mpr
      dsimp [k]
      nlinarith only [lower,mul_nonneg (by linarith : 0≤h-1000) hpos.le,hlarge]
    exact (mul_le_mul_of_nonneg_left sq kpos.le).trans second

  refine ⟨⟨h,k,u,l,Real.log (P/h),Real.log P,rfl,rfl,rfl,rfl,rfl,rfl,kpos,hpos,hu,hu1,c,ratio,hl,
    hhigh,θ,by linarith only [log],small⟩⟩

/-- The floor of the square root changes the retention and Bell slope by the
small relative errors used in the finite entropy calculation. -/
theorem wide_channel_parameters {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    1/2 ≤ Q.l ∧ Q.l ≤ 0.5001 ∧ Q.theta ≤ 0.501*Q.L ∧ 0.999*Real.sqrt p ≤ Q.root := by
  let P : ℝ := p
  let h := Q.root
  have hp : 0 < P := by dsimp [P]; exact_mod_cast (Fact.out : p.Prime).pos
  have hl : 336 ≤ Real.log P := Q.L_eq ▸ big
  have h0 : 0 ≤ Real.log P := by linarith
  have expo := Real.pow_div_factorial_le_exp (Real.log P) h0 6
  rw [Real.exp_log hp] at expo
  norm_num [Nat.factorial] at expo
  have mass : 10^10 ≤ P := by nlinarith only [expo,pow_le_pow_left₀ (by norm_num : 0≤(336:ℝ)) hl 6]
  have floorU : h^2 ≤ P := by dsimp [h,P]; rw [Q.root_eq]; exact_mod_cast Nat.sqrt_le' p
  have floorL : P < (h+1)^2 := by dsimp [h,P]; rw [Q.root_eq]; exact_mod_cast Nat.lt_succ_sqrt' p
  have hp' : 0 < h := Q.root_pos
  have hsize : 10000 ≤ h := by
    by_contra! small
    nlinarith only [mass,floorL,mul_pos (by linarith : 0<10000-h) (by linarith : 0<10002+h)]
  have den : 0 < P+h^2-2*h := by nlinarith only [floorU,mul_pos hp' (by linarith : 0<h-2)]
  have retention : Q.l ≤ 0.5001 := by
    rw [Q.l_eq]; apply (div_le_iff₀ den).mpr
    change P-h ≤ 0.5001*(P+h^2-2*h)
    nlinarith only [floorL,mul_nonneg (by linarith : 0≤h-10000) hp'.le,hsize]
  have close : 0.999*Real.sqrt P ≤ h := by
    have r : Real.sqrt P ≤ h+1 := Real.sqrt_le_iff.mpr ⟨by linarith,floorL.le⟩
    linarith only [r,hsize]
  have rootPos := Real.sqrt_pos.mpr hp
  have logs := Real.log_le_log (mul_pos (by norm_num) rootPos) close
  rw [Real.log_mul (by norm_num) rootPos.ne',Real.log_sqrt hp.le] at logs
  have lowLog := Real.log_le_sub_one_of_pos (by norm_num : 0<(0.999:ℝ)⁻¹)
  rw [Real.log_inv] at lowLog
  refine ⟨?_,retention,?_,close⟩
  · rw [Q.l_eq,Q.root_eq]; exact SMContactRates.retention_half (Fact.out : p.Prime).one_lt
  · rw [Q.theta_eq,Q.L_eq,Real.log_div hp.ne' hp'.ne']
    change Real.log P-Real.log h ≤ 0.501*Real.log P
    linarith only [lowLog,logs,hl]

theorem retention_current {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    0.4999 ≤ 1-Q.l := by linarith only [(wide_channel_parameters Q big).2.1]

theorem theta_current {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 336 ≤ Q.L) :
    Q.theta ≤ 0.501*Q.L := (wide_channel_parameters Q big).2.2.1

end Nonadditivity.QualitativeParameters
