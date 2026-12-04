import CapacityGap.SMFiniteShiftStrip
import CapacityGap.Affinity
import QIT.States.TraceNorm.Variational

/-! Spectral multipliers and boundary phases for the tilted query test. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The complex spectral multiplier in a given orthonormal eigenbasis. -/
def spec (U : unitary (Mat d)) (f : d → ℂ) : Mat d :=
  Unitary.conjStarAlgAut ℂ (Mat d) U (Matrix.diagonal f)

theorem spec_mul (U : unitary (Mat d)) (f g : d → ℂ) :
    spec U f * spec U g = spec U (fun i => f i*g i) := by
  simp only [spec, ←map_mul, Matrix.diagonal_mul_diagonal]

theorem spec_one (U : unitary (Mat d)) : spec U (fun _ => 1) = 1 := by
  rw [spec,Matrix.diagonal_one,map_one]

theorem spec_smul (U : unitary (Mat d)) (c : ℂ) (f : d → ℂ) :
    c • spec U f = spec U (fun i => c*f i) := by
  rw [spec, ←map_smul, ←Matrix.diagonal_smul]
  rfl

theorem spec_adj (U : unitary (Mat d)) (f : d → ℂ) :
    (spec U f)ᴴ = spec U (fun i => star (f i)) := by
  change star ((Unitary.conjStarAlgAut ℂ (Mat d) U) _) = _
  rw [←map_star]
  simp only [spec,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  rfl

/-- Eigenprojectors, multiplied by the zeroth-order weights of the flow. -/
def terms (U : unitary (Mat d)) (b : d → ℂ) (i : d) : Mat d :=
  b i • spec U (fun j => if j=i then 1 else 0)

theorem sum_terms (U : unitary (Mat d)) (b f : d → ℂ) :
    ∑ i, f i • terms U b i = spec U (fun i => f i*b i) := by
  simp only [terms, smul_smul, spec, ←map_smul, ←map_sum]
  congr 1
  ext j k : 1
  by_cases jk : j = k
  · subst k
    simp [Matrix.sum_apply,Matrix.smul_apply,mul_ite]
  · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ jk]

theorem sum_terms_one (U : unitary (Mat d)) (b : d → ℂ) :
    ∑ i, terms U b i = spec U b := by
  simpa only [one_smul,one_mul] using sum_terms U b (fun _ => 1)

theorem flow_terms (U : unitary (Mat d)) (b : d → ℂ) (s : d → ℝ) (z : ℂ) :
    flow (terms U b) s z = spec U (fun i => Complex.exp (z*(s i:ℂ))*b i) := sum_terms U b _

/-- Unitary formed from the imaginary part of a spectral exponential. -/
def phase (U : unitary (Mat d)) (s : d → ℝ) (z : ℂ) : unitary (Mat d) := by
  let v (i : d) := Complex.exp ((z.im*(s i):ℝ)*Complex.I)
  refine ⟨spec U v, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change spec U v*(spec U v)ᴴ=1
  rw [spec_adj,spec_mul,←spec_one U]
  congr 1
  funext i
  rw [show v i*star (v i)=(Complex.normSq (v i):ℂ) from Complex.mul_conj _,
    Complex.normSq_eq_norm_sq]
  simp [v,Complex.norm_exp]

/-- At either boundary the radial and phase parts factor in either order. -/
theorem flow_factor (U : unitary (Mat d)) (b : d → ℝ) (s : d → ℝ) (z : ℂ) :
    let R := spectral U (fun i => b i*Real.exp (z.re*s i))
    let V := (phase U s z : Mat d)
    flow (terms U (fun i => (b i:ℂ))) s z = R*V ∧ R*V=V*R := by
  intro R V
  have phi (i : d) : Complex.exp (z*(s i:ℂ)) =
      (Real.exp (z.re*s i):ℂ) * Complex.exp ((z.im*s i:ℝ)*Complex.I) := by
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  change _ = spec U _*spec U _ ∧ spec U _*spec U _=spec U _*spec U _
  simp only [flow_terms,spec_mul,phi, Complex.ofReal_mul]
  exact ⟨congrArg (spec U) (funext fun i => by ring),congrArg (spec U) (funext fun i => by ring)⟩

/-- A product of contractions is again a contraction, in the matrix order. -/
theorem contraction_mul (X Y : Mat d) (hx : Xᴴ*X ≤ 1) (hy : Yᴴ*Y ≤ 1) :
    (X*Y)ᴴ*(X*Y) ≤ 1 := by
  have h := (Matrix.le_iff.mp hx).conjTranspose_mul_mul_same Y
  have first : (X*Y)ᴴ*(X*Y) ≤ Yᴴ*Y := by
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc] using h
  exact first.trans hy

/-- A normalized positive input bounds the trace of every physical contraction. -/
theorem state_trace_contraction (a : DensityMatrix d) (P : Mat d) (hP : Pᴴ*P ≤ 1) :
    ‖(a.matrix*P).trace‖ ≤ 1 := by
  simpa only [QIT.traceNorm_posSemidef_eq_trace_re _ a.positive, a.normalized,Complex.one_re] using
    QIT.traceNorm_variational_contraction_abs_trace_le a.matrix P hP

end Nonadditivity.SMFiniteShift
