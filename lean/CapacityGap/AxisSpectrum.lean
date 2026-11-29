import CapacityGap.ChartFourier

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)

def coeff (x j : ZMod p) : ℂ := (p : ℂ)⁻¹ * ZMod.stdAddChar (-x*j)

def projection (x : ZMod p) : Matrix R R ℂ := ∑ j, coeff x j • X.W (j • v)

private theorem sum_char (k : ZMod p) :
    ∑ j : ZMod p, ZMod.stdAddChar (k*j) = if k=0 then (p:ℂ) else 0 := by
  by_cases h : k=0
  · simp [h]
  · rw [if_neg h]
    let ψ := ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft k)
    change ∑ j : ZMod p, ψ j=0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    apply ZMod.injective_stdAddChar
    have he : ψ 1=1 := by simp [hz]
    simpa [ψ] using he

include ha in
private theorem same_axis (j k : ZMod p) : X.W (j • v)*X.W (k • v) = X.W ((j+k) • v) := by
  simp [X.mul,ha v,add_smul]

include ha in
theorem eigen (j x : ZMod p) :
    X.W (j • v)*projection B X v x = ZMod.stdAddChar (x*j) • projection B X v x := by
  unfold projection
  rw [Matrix.mul_sum,Finset.smul_sum]
  simp only [Matrix.mul_smul,same_axis B X ha v]
  let f (k : ZMod p) := (ZMod.stdAddChar (x*j)*coeff x k) • X.W (k • v)
  have he (k : ZMod p) : coeff x k = ZMod.stdAddChar (x*j)*coeff x (j+k) := by
    simp only [coeff]
    rw [mul_left_comm,←AddChar.map_add_eq_mul]
    congr 2
    ring
  calc
    _ = ∑ k : ZMod p, f (j+k) := Finset.sum_congr rfl (fun k _ => by rw [he k])
    _ = ∑ k : ZMod p, f k := Equiv.sum_comp (Equiv.addLeft j) f
    _ = _ := by simp only [f,smul_smul]

include ha in
/-- Different spectral blocks are orthogonal. -/
theorem mul_projection (x y : ZMod p) :
    projection B X v x * projection B X v y = if x=y then projection B X v y else 0 := by
  rw [projection,Matrix.sum_mul]
  simp only [Matrix.smul_mul,eigen B X ha v,smul_smul,←Finset.sum_smul]
  have h (j : ZMod p) : coeff x j*ZMod.stdAddChar (y*j) =
      (p:ℂ)⁻¹*ZMod.stdAddChar ((y-x)*j) := by
    rw [coeff,mul_assoc,←AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [h,←Finset.mul_sum,sum_char]
  by_cases e : x=y
  · subst y; simp [(Fact.out : p.Prime).ne_zero]
  · simp [e,sub_ne_zero.mpr (Ne.symm e)]

/-- The spectral projections sum to identity, also on a multiple-copy
realization of the cyclic Weyl action. -/
theorem sum_projection : ∑ x, projection B X v x=1 := by
  unfold projection
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h (j x : ZMod p) : -x*j=(-j)*x := by ring
  simp only [coeff,h,←Finset.mul_sum,sum_char,neg_eq_zero,mul_ite,mul_zero,ite_smul,zero_smul]
  simp [X.zero,(Fact.out : p.Prime).ne_zero]

theorem trace_projection (hv : v ≠ 0) (x : ZMod p) :
    (projection B X v x).trace=(p:ℂ)⁻¹ * Fintype.card R := by
  simp only [projection,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,X.trace,smul_eq_zero,hv,
    or_false,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [coeff]

private theorem star_char (a : ZMod p) : star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem hermitian (x : ZMod p) : (projection B X v x).IsHermitian := by
  change (projection B X v x)ᴴ=_
  unfold projection
  rw [Matrix.conjTranspose_sum]
  have he (j : ZMod p) : (coeff x j • X.W (j • v))ᴴ = coeff x (-j) • X.W ((-j) • v) := by
    rw [Matrix.conjTranspose_smul,neg_smul,X.adjoint]
    congr 1
    change star (coeff x j)=coeff x (-j)
    simp [coeff,star_char]
  simp only [he]
  exact Equiv.sum_comp (Equiv.neg (ZMod p)) (fun j => coeff x j • X.W (j • v))

include ha in
theorem nonneg (x : ZMod p) : 0 ≤ projection B X v x := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self (projection B X v x)).nonneg
  simpa only [(hermitian B X v x).eq,mul_projection B X ha v,if_true] using h

include ha in
/-- Conjugation by a word displaces the cyclic eigenvalue by its measured symplectic pairing. -/
theorem shift [Fintype V] [Nonempty R] (h₂ : (2:ZMod p)≠0) (w : V) (x : ZMod p) :
    X.W w*projection B X v x = projection B X v (x+B v w)*X.W w := by
  have hm : X.W w*projection B X v x*(X.W w)ᴴ = projection B X v (x+B v w) := by
    unfold projection
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      ChartFourier.conjugate B X ha h₂,smul_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [coeff,coeff,mul_assoc,←AddChar.map_add_eq_mul]
    congr 2
    simp [(ha.neg_eq v w).symm]
    ring
  have hu := (Unitary.mem_iff.mp (WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero w)).1
  have h := congrArg (fun z => z*X.W w) hm
  simpa only [Matrix.mul_assoc,show (X.W w)ᴴ*X.W w=1 from hu,Matrix.mul_one] using h

end Nonadditivity.AxisSpectrum
