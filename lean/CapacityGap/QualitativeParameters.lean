import CapacityGap.Contact
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Contact parameters for the qualitative separation. A single finite
prime is chosen before taking the cofinal sequence of channel dimensions. -/
noncomputable section
namespace Nonadditivity.QualitativeParameters
open Contact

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

end Nonadditivity.QualitativeParameters
