import CapacityGap.Contact
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Contact parameters for the qualitative separation. A single finite
prime is chosen before taking the cofinal sequence of channel dimensions. -/
noncomputable section
namespace Nonadditivity.QualitativeParameters
open Contact

theorem exists_prime : ∃ p : ℕ, p.Prime ∧ 10^8 ≤ Real.log (p:ℝ) := by
  obtain ⟨p,ge,hp⟩ := Nat.exists_infinite_primes ⌈Real.exp (10^8:ℝ)⌉₊
  refine ⟨p,hp,?_⟩
  have h : Real.exp (10^8:ℝ) ≤ (p:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ge)
  simpa using Real.log_le_log (Real.exp_pos _) h

structure Bounds (p : ℕ) where
  root : ℝ
  k : ℝ
  u : ℝ
  l : ℝ
  theta : ℝ
  L : ℝ
  root_eq : root=Nat.sqrt p
  k_eq : k=(p:ℝ)-1
  u_eq : u=((p:ℝ)-root)/(root*((p:ℝ)-1))
  l_eq : l=((p:ℝ)-root)/((p:ℝ)+root^2-2*root)
  theta_eq : theta=Real.log ((p:ℝ)/root)
  L_eq : L=Real.log (p:ℝ)
  kpos : 0<k
  root_pos : 0<root
  u_pos : 0<u
  u_lt_one : u<1
  contact : l=u*(1+k*u)/(1+k*u^2)
  ratio : 1+k*u=(p:ℝ)/root
  retention_lo : 0.49≤l
  retention_hi : l≤0.51
  rate : L/2≤theta
  log_root : Real.log root ≤ L/2
  moment_weight : k*u^2 ≤ 1.02

theorem Bounds.ceiling {p : ℕ} (Q : Bounds p) : Real.log (1+Q.k*Q.u^2) ≤ 0.71 := by
  have pos : 0 < 1 + Q.k*Q.u^2 := by nlinarith [mul_nonneg Q.kpos.le (sq_nonneg Q.u)]
  have bound := Real.log_le_log pos (show 1+Q.k*Q.u^2 ≤ 2*1.01 by linarith only [Q.moment_weight])
  rw [Real.log_mul (by norm_num) (by norm_num)] at bound
  linarith only [bound, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.01), Real.log_two_lt_d9]

theorem bounds (p : ℕ) (big : 10^8 ≤ Real.log (p:ℝ)) : Nonempty (Bounds p) := by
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
  have lp := Real.log_le_sub_one_of_pos ppos
  change 10^8 ≤ Real.log P at big
  have pbig : 10^8 ≤ P := by linarith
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

end Nonadditivity.QualitativeParameters
