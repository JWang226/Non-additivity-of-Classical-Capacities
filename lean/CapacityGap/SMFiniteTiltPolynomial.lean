import CapacityGap.SMFiniteTiltEigen
import CapacityGap.SMFiniteTiltInterpolation

/-! The value and derivative of the finite displacement polynomial at zero. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix Complex
open scoped Matrix ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y]
local notation "Mat" => Matrix d d ℂ

private def invRoot (x : ℝ) : ℂ := ((Real.sqrt x)⁻¹ : ℝ)
private def logRoot (x : ℝ) : ℝ := Real.log x / 2

/-- Entries of the orbit correlation with the inverse square root on its support. -/
def orbitCoeff (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ) (a : Y × d × d) : ℂ :=
  q * R a.1 a.2.2 a.2.1 *
    (X a.2.1 a.2.2 * invRoot (b a.2.1) * invRoot (b a.2.2))

def orbitExponent (w : Y → ℝ) (b : d → ℝ) (a : Y × d × d) : ℝ :=
  Real.log (w a.1) + logRoot (b a.2.1) + logRoot (b a.2.2)

private theorem average_kernel (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (k : d → d → ℂ) :
    (∑ y, ∑ i, ∑ j, (q : ℂ)*R y j i*k i j) = ∑ i, (b i : ℂ)*k i i := by
  classical
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, Matrix.diagonal (fun i => (b i : ℂ)) j i * k i j := by
      apply sum_congr rfl
      intro j _
      rw [←sum_mul,←mul_sum,avg]
    _ = _ := by simp [Matrix.diagonal]

private theorem root_support {x : ℝ} (hx : 0 ≤ x) :
    (x:ℂ) * invRoot x * invRoot x = (if x = 0 then 0 else 1 : ℂ) := by
  by_cases h : x = 0
  · simp [h,invRoot]
  rw [if_neg h]
  dsimp [invRoot]
  norm_cast
  have hs := (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm h))).ne'
  field_simp [hs]
  exact (Real.sq_sqrt hx).symm

theorem orbit_polynomial_zero (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i = 1)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (geom : ∀ f : ℝ → ℝ, (∑ i, X i i * (f (b i) : ℂ)) = ∑ i, (b i : ℂ) * (f (b i) : ℂ)) :
    ∑ a, orbitCoeff X R q b a = 1 := by
  simp only [Fintype.sum_prod_type,orbitCoeff,average_kernel R q b avg]
  let f (x : ℝ) : ℝ := if x = 0 then 0 else 1
  have sf (i : d) : (b i : ℂ)*(X i i*invRoot (b i)*invRoot (b i)) =
      X i i*(f (b i):ℂ) := by
    rw [show (b i : ℂ)*(X i i*invRoot (b i)*invRoot (b i)) =
      X i i*((b i : ℂ)*invRoot (b i)*invRoot (b i)) by ring,root_support (hb i)]
    by_cases hi : b i = 0 <;> simp [f,hi]
  rw [sum_congr rfl fun i _ => sf i,geom f]
  norm_cast
  convert mass using 1
  exact sum_congr rfl fun i _ => by by_cases hi : b i = 0 <;> simp [f,hi]

/-- The logarithmic derivative is the orbit mean of log w plus the reference entropy term. -/
theorem orbit_polynomial_derivative (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (w : Y → ℝ)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (geom : ∀ f : ℝ → ℝ, (∑ i, X i i * (f (b i) : ℂ)) = ∑ i, (b i : ℂ) * (f (b i) : ℂ)) :
    let Z := diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ))
    (∑ a, orbitCoeff X R q b a * (orbitExponent w b a : ℂ)).re =
      (∑ y, (q*(X*Z*R y*Z).trace.re)*Real.log (w y)) + ∑ i, b i*Real.log (b i) := by
  intro Z
  let k (i j : d) : ℂ := X i j * invRoot (b i) * invRoot (b j)
  let l (i j : d) : ℂ := k i j * ((logRoot (b i) + logRoot (b j) : ℝ) : ℂ)
  let s (y : Y) (i j : d) : ℂ := (q:ℂ)*R y j i*k i j
  have split (a : Y×d×d) : orbitCoeff X R q b a*(orbitExponent w b a:ℂ) =
      s a.1 a.2.1 a.2.2*(Real.log (w a.1):ℂ) + q*R a.1 a.2.2 a.2.1*l a.2.1 a.2.2 := by
    dsimp only [orbitCoeff,orbitExponent,s,l,k]; push_cast; ring
  have weighted (y : Y) : (∑ i, ∑ j, s y i j) = (q:ℂ)*(X*Z*R y*Z).trace := by
    rw [trace_diagonal_pair]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [s,k,invRoot]; ring
  have spectral (i : d) : (b i : ℂ)*l i i = X i i * (Real.log (b i) : ℂ) := by
    calc
      _ = X i i * (((b i:ℂ)*invRoot (b i)*invRoot (b i))*(Real.log (b i):ℂ)) := by
        dsimp [l,k,logRoot]; push_cast; ring
      _ = _ := by rw [root_support (hb i)]; split_ifs with h <;> simp [*]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  simp_rw [←Finset.sum_mul,weighted]
  rw [average_kernel R q b avg l,sum_congr rfl fun i _ => spectral i,geom Real.log]
  simp only [Complex.add_re,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]

/-- Writing the exponential polynomial as a displaced-state trace at every point of the strip. -/
theorem orbit_polynomial_value (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (w : Y → ℝ) (z : ℂ) :
    let D := diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ) *
      Complex.exp (z * ((Real.log (b i)/2 : ℝ) : ℂ)))
    (∑ a, orbitCoeff X R q b a * Complex.exp (z*(orbitExponent w b a:ℂ))) =
      ∑ y, (q:ℂ)*Complex.exp (z*(Real.log (w y):ℂ))*(X*D*R y*D).trace := by
  intro D
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [trace_diagonal_pair]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only [orbitCoeff,orbitExponent,logRoot,invRoot]
  simp only [Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

end Nonadditivity.SMFiniteTilt
