import CapacityGap.SMFiniteTiltEigen
import CapacityGap.SMFiniteTiltPhase

/-! Endpoint norms of the analytic family for the fixed-mask collision gain. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Channels Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- Diagonal flow on an eigenvalue of the reference state; the inverse at
zero is the supported pseudoinverse. -/
def diagFlow (z : ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt x)⁻¹:ℝ) * Complex.exp (z * ((Real.log x/2 : ℝ):ℂ))

private theorem norm_flow (z : ℂ) (x : ℝ) :
    ‖diagFlow z x‖ = (Real.sqrt x)⁻¹ * Real.exp (z.re*(Real.log x/2)) := by
  rw [diagFlow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem right_flow {z : ℂ} (hz : z.re=1) (x : ℝ) : ‖diagFlow z x‖ ≤ 1 := by
  rw [norm_flow,hz,one_mul,Real.exp_half]
  rcases le_or_gt x 0 with h | h
  · simp [Real.sqrt_eq_zero_of_nonpos h]
  · rw [Real.exp_log h, inv_mul_cancel₀ (Real.sqrt_pos.mpr h).ne']

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem left_average {G : Type*} [Fintype G] [AddCommGroup G]
    (U : G → unitary (Matrix d d ℂ))
    (act : ∀ y z X, translate U y (translate U z X)=translate U (y+z) X)
    (ρ : Matrix d d ℂ) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (mass : ∑ i,b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (f : ℝ → ℂ) (radius : ∀ x, 0<x → ‖f x‖^2 = x⁻¹) :
    let F := Matrix.diagonal (fun i => f (b i))
    (Fintype.card G:ℝ)⁻¹ * ∑ y, (ρ*F*translate U y ρ*Fᴴ).trace.re = 1 := by
  intro F
  let q := (Fintype.card G:ℝ)⁻¹
  have orbit : ((q:ℂ) • ∑ y, translate U y ρ) = Matrix.diagonal (fun i => (b i:ℂ)) := by
    simpa [q,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,translate,Finset.smul_sum] using href
  let support (x : ℝ) : ℝ := if x=0 then 0 else 1
  have localEq (i : d) : f (b i)*(b i:ℂ)*star (f (b i)) = (support (b i):ℂ) := by
    by_cases h : b i=0
    · simp [h,support]
    · rw [show f (b i)*(b i:ℂ)*star (f (b i)) = (b i:ℂ)*(f (b i)*star (f (b i))) by ring]
      rw [show f (b i)*star (f (b i)) = (Complex.normSq (f (b i)):ℂ) from Complex.mul_conj _,
        Complex.normSq_eq_norm_sq,radius _ (lt_of_le_of_ne (hb i) (Ne.symm h))]
      simp [support,h]
  have traceEq : (ρ*F*Matrix.diagonal (fun i => (b i:ℂ))*Fᴴ).trace =
      ∑ i, ρ i i*(support (b i):ℂ) := by
    simp only [F,Matrix.diagonal_conjTranspose,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal]
    apply sum_congr rfl
    intro i _
    change ρ i i*f (b i)*(b i:ℂ)*star (f (b i)) = _
    rw [←localEq i]
    ring
  have finalSum : (∑ i, (b i:ℂ)*(support (b i):ℂ))=1 := by
    have each (i) : (b i:ℂ)*(support (b i):ℂ)=(b i:ℂ) := by by_cases h : b i=0 <;> simp [support,h]
    simp only [each,←Complex.ofReal_sum,mass,Complex.ofReal_one]
  calc
    _ = (ρ*F*((q:ℂ) • ∑ y,translate U y ρ)*Fᴴ).trace.re := by
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_smul,
        Matrix.trace_sum,smul_eq_mul,Complex.re_ofReal_mul, Complex.re_sum,q]
    _ = 1 := by rw [orbit,traceEq,spectral_mass U act ρ b href support, finalSum, Complex.one_re]

/-- The Bernoulli sum of masked purities is positive for a normalized
input, without a full-rank hypothesis. -/
theorem phase_budget_pos {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (mass : ∑ i,b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0<K) (hη : 0<η) (hη' : η<1) :
    0 < ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t)) := by
  have unit : ρ.trace=1 := by
    rw [← (KrausChannel.uniformUnitary U).trace_map ρ,href,Matrix.trace_diagonal,←Complex.ofReal_sum,mass,Complex.ofReal_one]
  let a : DensityMatrix d := ⟨ρ,hρ,unit⟩
  apply sum_pos _ univ_nonempty
  intro t _
  refine mul_pos (prod_pos fun i _ => by cases t i <;> simp [hη, sub_pos.mpr hη']) (mul_pos (pow_pos (inv_pos.mpr hK) _) ?_)
  let σ := (MaskAction.conditionalChannel (fun i => decide (i ∈ trueSites t)) U).output a
  change 0 < (σ.matrix*σ.matrix).trace.re
  rw [σ.trace_square_eq_purity,Complex.ofReal_re]
  exact σ.purity_pos

/-- Arithmetic Hilbert--Schmidt bounds for the two diagonal phase
placements give both strip norms of the same physical orbit. -/
theorem trace_boundary {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i)
    (mass : ∑ i, b i=1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    let D (z : ℂ) := Matrix.diagonal (fun i => diagFlow z (b i))
    let q := (Fintype.card (Fin m → ZMod p):ℝ)⁻¹
    let F (z : ℂ) := ∑ y, (q:ℂ)*Complex.exp (z*((Real.log (phaseWeight p η K y)):ℂ))*
      (ρ*D z*translate U y ρ*D z).trace
    let A := ∑ t, Tilt.maskMass η t*(K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t))
    (∀ z : ℂ, z.re=0 → ‖F z‖ ≤ 1) ∧ (∀ z : ℂ, z.re=1 → ‖F z‖ ≤ A) := by
  intro D q F A
  let w := phaseWeight (m:=m) p η K
  let R y := translate U y ρ
  have posw (y) : 0 < w y := by
    apply prod_pos
    intro i _
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hη') (mul_nonneg hη.le (by split <;> positivity))
  have qp : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hR (y) : (R y).PosSemidef := hρ.mul_mul_conjTranspose_same (U y : Matrix d d ℂ)
  let V (z : ℂ) (y) := (ρ*D z*R y*(D z)ᴴ).trace.re
  let W (z : ℂ) (y) := (ρ*(D z)ᴴ*R y*D z).trace.re
  have both (z : ℂ) (a : (Fin m → ZMod p) → ℝ) {bound : ℝ}
      (weight : ∀ y, ‖Complex.exp (z*((Real.log (w y)):ℂ))‖ = a y)
      (v : q*∑ y, a y*V z y ≤ bound) (v' : q*∑ y, a y*W z y ≤ bound) : ‖F z‖ ≤ bound := by
    have each (y) : ‖(q:ℂ)*Complex.exp (z*((Real.log (w y)):ℂ))*
        (ρ*D z*R y*D z).trace‖ ≤ (q*(a y*V z y)+q*(a y*W z y))/2 := by
      simp only [norm_mul,weight,Complex.norm_real,Real.norm_of_nonneg qp]
      have scaled := mul_le_mul_of_nonneg_left (trace_phase_cs ρ (R y) (D z) hρ (hR y))
        (mul_nonneg qp (show 0 ≤ a y by rw [←weight y]; exact norm_nonneg _))
      change q * a y * _ ≤ q*a y*((V z y+W z y)/2) at scaled
      linarith only [scaled]
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum (s:=univ) (fun y _ => each y)).trans ?_
    rw [←sum_div,sum_add_distrib,←mul_sum,←mul_sum]
    linarith only [v,v']
  have con (z : ℂ) : (D z)ᴴ = Matrix.diagonal (fun i => star (diagFlow z (b i))) :=
    Matrix.diagonal_conjTranspose _
  constructor
  · intro z hz
    have normLeft (x : ℝ) (hx : 0 < x) : ‖diagFlow z x‖^2 = x⁻¹ := by
      rw [norm_flow,hz,zero_mul,Real.exp_zero,mul_one,inv_pow,Real.sq_sqrt hx.le]
    have v := left_average U (translate_add U hmul) ρ b hb mass href (diagFlow z) normLeft
    have v' := left_average U (translate_add U hmul) ρ b hb mass href (fun x => star (diagFlow z x))
      (fun x hx => by simpa only [norm_star] using normLeft x hx)
    apply both z (fun _ => 1)
    · intro y
      rw [Complex.norm_exp,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero,hz,zero_mul,Real.exp_zero]
    · simpa only [one_mul,V,D,q,R] using v.le
    · simp only [one_mul,W,←con,Matrix.conjTranspose_conjTranspose] at v' ⊢
      exact v'.le
  · intro z hz
    have v := weighted_phase_bound U hmul ρ hρ b href K η hK hη hη' (diagFlow z) (right_flow hz)
    have v' := weighted_phase_bound U hmul ρ hρ b href K η hK hη hη' (fun x => star (diagFlow z x))
      (fun x => by simpa only [norm_star] using right_flow hz x)
    apply both z w
    · intro y
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hz,one_mul,
        Real.exp_log (posw y)]
    · exact v
    · simp only [W,←con,Matrix.conjTranspose_conjTranspose] at v' ⊢
      exact v'

end Nonadditivity.SMFiniteTilt
