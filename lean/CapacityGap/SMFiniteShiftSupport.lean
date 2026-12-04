import CapacityGap.SMFiniteShiftSpectrum

/-! Support and scalar logarithm bounds for finite binary query tests. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

def live (x : ℝ) : ℝ := if x=0 then 0 else 1

theorem spectral_mul (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i*g i) := by
  simp only [spectral,←map_mul, Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]

theorem support (a b : DensityMatrix d) {K : ℝ} (dom : a.matrix ≤ K • b.matrix) :
    let P := spectral (basis b) (fun i => live (b.weights i))
    a.matrix*P=a.matrix ∧ P*a.matrix=a.matrix ∧ P*P=P ∧ Pᴴ=P ∧ P ≤ 1 := by
  intro P
  have ph : Pᴴ=P := (spectral_psd (basis b) _ (fun i => by simp only [live]; split <;> norm_num)).isHermitian.eq
  have sq : P*P=P := by
    dsimp only [P]; rw [spectral_mul]; congr 1; funext i; simp only [live]; split <;> norm_num
  have bp : b.matrix*P=b.matrix := by
    dsimp only [P]
    conv_lhs => rw [←spectral_weights b,spectral_mul]
    rw [←spectral_weights b]
    congr 1; funext i; by_cases h : b.weights i=0 <;> simp [live,h]
  let Q := 1-P
  have hermQ : Qᴴ=Q := by simp [Q,ph]
  have bQ : b.matrix*Q=0 := by simp [Q,Matrix.mul_sub,bp]
  have nonneg := a.positive.conjTranspose_mul_mul_same Q
  have le := (Matrix.le_iff.mp dom).conjTranspose_mul_mul_same Q
  change (Qᴴ*(K • b.matrix-a.matrix)*Q).PosSemidef at le
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,bQ,Matrix.mul_zero,smul_zero,zero_sub] at le
  have zero : Qᴴ*(a.matrix*Q)=0 := le_antisymm (neg_nonneg.mp le.nonneg)
    (by simpa only [Matrix.mul_assoc] using nonneg.nonneg)
  have hroot : (root a*Q)ᴴ*(root a*Q)=0 := by
    rw [Matrix.conjTranspose_mul,(root_psd a).isHermitian.eq,Matrix.mul_assoc,
      ←Matrix.mul_assoc (root a),root_sq,zero]
  have gate : root a*Q=0 := (CStarRing.star_mul_self_eq_zero_iff (root a*Q)).mp hroot
  have aq : a.matrix*Q=0 := by rw [←root_sq a, Matrix.mul_assoc,gate,Matrix.mul_zero]
  have ap : a.matrix*P=a.matrix := (sub_eq_zero.mp (by simpa only [Q,Matrix.mul_sub,Matrix.mul_one] using aq : a.matrix-a.matrix*P=0)).symm
  have psd := Matrix.posSemidef_conjTranspose_mul_self Q
  rw [hermQ] at psd
  have qq : Q*Q=Q := by dsimp only [Q]; noncomm_ring [sq]
  rw [qq] at psd
  exact ⟨ap,by simpa only [Matrix.conjTranspose_mul,a.positive.isHermitian.eq,ph] using congrArg Matrix.conjTranspose ap,
    sq,ph, Matrix.le_iff.mpr psd⟩

/-- For an effect, the logarithm of one plus c times its eigenvalue lies
above the line joining its values at zero and one. -/
theorem log_chord {x c : ℝ} (hx : 0≤x) (hx' : x≤1) (hc : 0<c) :
    x*Real.log (1+c) ≤ Real.log (1+c*x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (x:=(1:ℝ)) (y:=1+c)
    (show 0<(1:ℝ) by norm_num) (show 0<1+c by linarith) (sub_nonneg.mpr hx') hx (sub_add_cancel _ _)
  simpa only [smul_eq_mul,Real.log_one,mul_zero,zero_add,
    show (1-x)*1+x*(1+c)=1+c*x by ring] using h

end Nonadditivity.SMFiniteShift
