import CapacityGap.SMFiniteTiltDefs
import CapacityGap.Collision

/-! Normalization and single-coordinate marginals of the collision law.
All inverses below use the positive support of the reference state. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {m p : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

/-- The expected logarithmic weight uses only the one-coordinate marginals. -/
theorem log_weight_mean (μ : V → ℝ) (G : Fin m → ℝ) {K η : ℝ}
    (hK : 0 < K) (hη : 0 ≤ η) (hη' : η < 1) (mass : ∑ y, μ y = 1)
    (marginal : ∀ j, (∑ y, if y j = 0 then μ y else 0) = G j / p) :
    ∑ y, μ y * Real.log (∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))) =
      Real.log 2 * ∑ j, gain p η K⁻¹ (G j) := by
  let a := 1-η
  let v := a+η*((p:ℝ)/K)
  have ha := sub_pos.mpr hη'
  have hv : 0 < v := add_pos_of_pos_of_nonneg ha (mul_nonneg hη (div_nonneg (Nat.cast_nonneg _) hK.le))
  have valEq (y : V) (j : Fin m) : (1-η+η*(if y j=0 then (p:ℝ)/K else 0)) =
      if y j=0 then v else a := by split_ifs <;> simp [a,v]
  have entry (y : V) (j : Fin m) :
      μ y*Real.log (if y j=0 then v else a) =
        μ y*Real.log a + (if y j=0 then μ y else 0)*Real.log (v/a) := by
    by_cases h : y j = 0
    · rw [if_pos h, if_pos h, Real.log_div hv.ne' (show a ≠ 0 from ha.ne')]
      ring
    · rw [if_neg h, if_neg h, zero_mul, add_zero]
  have eq (y : V) : Real.log (∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))) =
      ∑ j, Real.log (if y j=0 then v else a) := by
    simp_rw [valEq]
    exact Real.log_prod (fun j _ => by split_ifs <;> positivity)
  simp_rw [eq, Finset.mul_sum, entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_add_distrib, ←sum_mul, ←sum_mul, mass, one_mul, marginal]
  dsimp only [gain,Real.logb]
  rw [show 1-η+η*(p:ℝ)*K⁻¹ = v by dsimp [v,a]; ring]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
  rfl

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

/-- The normalized whitened collision law realizes all the singleton collision
scores for the same physical twirl, including a singular reference spectrum. -/
theorem collision_marginals (U : V → unitary Mat)
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat)*(U z : Mat) = c • (U (y+z) : Mat))
    (ρ : Mat) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ))) :
    let Z := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ):ℂ))
    let μ (y : V) := (Fintype.card V : ℝ)⁻¹ * (ρ * Z * translate U y ρ * Z).trace.re
    (∑ y, μ y) = 1 ∧ ∀ j, (∑ y, if y j=0 then μ y else 0) =
      relativeSquare b ((MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).map ρ)/p := by
  classical
  intro Z μ
  let f (u : ℝ) := (Real.sqrt (Real.sqrt u))⁻¹
  let F := Matrix.diagonal (fun i => (f (b i) : ℂ))
  let X := F*ρ*F
  have hF : F*F = Z := by
    rw [show F*F = Matrix.diagonal (fun i => (f (b i):ℂ)*(f (b i):ℂ)) from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    funext i
    rw [←Complex.ofReal_mul, ←sq]
    simp only [f,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have filtered (y : V) : translate U y X = F*translate U y ρ*F := by
    have h := bin_filter_map U (translate_add U hm) ρ b href f (fun _ : Unit => y) ρ
    simpa [X,F,translate,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map] using h
  have weight (y : V) : (Fintype.card V : ℝ)⁻¹ * (X*translate U y X).trace.re = μ y := by
    dsimp only [μ]
    rw [filtered]
    have rot : (X*(F*translate U y ρ*F)).trace = (ρ*Z*translate U y ρ*Z).trace := by
      calc
        _ = (F*(ρ*(F*F)*translate U y ρ*F)).trace := by dsimp only [X]; congr 1; noncomm_ring
        _ = _ := by rw [Matrix.trace_mul_comm, ←hF]; congr 1; noncomm_ring
    rw [rot]
  have square (P : V → unitary Mat)
      (hP : ∀ y z M, translate P y (translate P z M) = translate P (y+z) M) :
      let Y := (KrausChannel.uniformUnitary P).map X
      (Y*Y).trace.re = ∑ y, (Fintype.card V : ℝ)⁻¹ *(X*translate P y X).trace.re := by
    have hc := congrArg Complex.re (twirl_square P hP X)
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_sum, ← Finset.mul_sum] using hc
  have norm := square U (translate_add U hm)
  dsimp only at norm
  simp_rw [weight] at norm
  have full := bin_filter_map U (translate_add U hm) ρ b href f id ρ
  change (KrausChannel.uniformUnitary U).map X = F*(KrausChannel.uniformUnitary U).map ρ*F at full
  rw [full,href] at norm
  have root4 (i : d) : (Real.sqrt (Real.sqrt (b i)))^4 = b i := by
    calc _ = ((Real.sqrt (Real.sqrt (b i)))^2)^2 := by ring
         _ = _ := by rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (hb i)]
  have each (i : d) : (f (b i)*b i*f (b i))*(f (b i)*b i*f (b i)) = b i := by
    by_cases hz : b i = 0
    · simp [f,hz]
    have pos := Real.sqrt_pos.2 (Real.sqrt_pos.2 (lt_of_le_of_ne (hb i) (Ne.symm hz)))
    dsimp only [f]
    field_simp [pos.ne']
    nlinarith only [root4 i, congrArg (b i * ·) (root4 i)]
  simp only [F,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,
    ←Complex.ofReal_mul,Complex.ofReal_re,each,mass] at norm
  refine ⟨norm.symm,?_⟩
  intro j
  let A : Finset (Fin m) := {j}
  let T := fun i => decide (i ∈ A)
  let U' (y : V) := U (MaskAction.erase T y)
  have add (y z : V) : MaskAction.erase T (y+z) = MaskAction.erase T y + MaskAction.erase T z := by
    ext i
    cases h : T i <;> simp [MaskAction.erase,h]
  have act (y z : V) (M : Mat) : translate U' y (translate U' z M) = translate U' (y+z) M := by
    exact (translate_add U hm _ _ _).trans (congrArg (fun x => translate U x M) (add y z).symm)
  have m := square U' act
  dsimp only at m
  change _ = ∑ y, (Fintype.card V : ℝ)⁻¹ * (X * translate U (MaskAction.erase T y) X).trace.re at m
  simp_rw [weight] at m
  rw [show (∑ y, μ (MaskAction.erase T y)) = p * ∑ y, if y j=0 then μ y else 0 by
    simpa [T,A] using erase_sum A μ] at m
  have fil := bin_filter_map U (translate_add U hm) ρ b href f (MaskAction.erase T) ρ
  change (KrausChannel.uniformUnitary U').map X = F*(MaskAction.conditionalChannel T U).map ρ*F at fil
  rw [fil] at m
  exact (eq_div_iff (by exact_mod_cast NeZero.ne p : (p:ℝ) ≠ 0)).mpr ((mul_comm ..).trans m.symm)

end Nonadditivity.SMFiniteTilt
