import CapacityGap.NonadditiveSingleWeight

/-! Hilbert--Schmidt estimates used to interpolate displaced output states. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

private def hsVec (A : Mat) : EuclideanSpace ℂ (d × d) := toLp 2 (Flagged.bellAmplitude A)

omit [DecidableEq d] in
private theorem hs_inner (A B : Mat) : ⟪hsVec A,hsVec B⟫_ℂ = (Aᴴ * B).trace := by
  unfold hsVec
  rw [EuclideanSpace.inner_toLp_toLp, ← Flagged.bell_overlap]
  simp [dotProduct,mul_comm]

omit [DecidableEq d] in
private theorem hs_sq (A : Mat) : ‖hsVec A‖^2 = (Aᴴ * A).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, hs_inner]
  rfl

/-- Arithmetic Cauchy--Schwarz for a bilinear trace against two positive matrices. -/
theorem trace_phase_cs (X R D : Mat) (hX : X.PosSemidef) (hR : R.PosSemidef) :
    ‖(X*D*R*D).trace‖ ≤
      ((X*D*R*Dᴴ).trace.re + (X*Dᴴ*R*D).trace.re)/2 := by
  let T := CFC.sqrt X
  let S := CFC.sqrt R
  have hT : Tᴴ = T := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have hTT : T*T=X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hSS : S*S=R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  let A := S*Dᴴ*T
  let B := S*D*T
  have rot (M : Mat) : (T*M*T).trace = (X*M).trace := by
    rw [Matrix.trace_mul_comm (T*M),←hTT,Matrix.mul_assoc]
  have ab : (Aᴴ*B).trace = (X*D*R*D).trace := by
    change ((S*Dᴴ*T)ᴴ*(S*D*T)).trace = _
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hT,hS]
    calc
      _ = (T*(D*(S*S)*D)*T).trace := by congr 1; noncomm_ring
      _ = _ := by rw [rot,hSS]; congr 1; noncomm_ring
  have aa (E : Mat) : ((S*E*T)ᴴ*(S*E*T)).trace = (X*Eᴴ*R*E).trace := by
    simp only [Matrix.conjTranspose_mul,hT,hS]
    calc
      _ = (T*(Eᴴ*(S*S)*E)*T).trace := by congr 1; noncomm_ring
      _ = _ := by rw [rot,hSS]; congr 1; noncomm_ring
  have h := norm_inner_le_norm (𝕜 := ℂ) (hsVec A) (hsVec B)
  rw [hs_inner,ab] at h
  have turnA : ‖hsVec A‖^2 = (X*D*R*Dᴴ).trace.re := by
    rw [hs_sq,show (Aᴴ*A).trace = _ from aa Dᴴ,Matrix.conjTranspose_conjTranspose]
  have turnB : ‖hsVec B‖^2 = (X*Dᴴ*R*D).trace.re := by rw [hs_sq,show (Bᴴ*B).trace = _ from aa D]
  nlinarith only [h,turnA,turnB,sq_nonneg (‖hsVec A‖-‖hsVec B‖)]

/-- Expansion of a diagonally filtered trace in the reference eigenbasis. -/
theorem trace_diagonal_pair (X R : Mat) (u v : d → ℂ) :
    (X * Matrix.diagonal u * R * Matrix.diagonal v).trace =
      ∑ i, ∑ j, X i j * R j i * u j * v i := by
  change (∑ i, ((X * Matrix.diagonal u * R) * Matrix.diagonal v) i i) = _
  simp only [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply (M := X * Matrix.diagonal u) (N := R),Matrix.mul_diagonal,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Nonadditivity.SMFiniteTilt
