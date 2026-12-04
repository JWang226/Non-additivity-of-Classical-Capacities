import CapacityGap.Affinity

/-! The Hilbert–Schmidt estimate on the right edge of the finite shift interpolation. -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

private def hs (X : Mat d) : EuclideanSpace ℂ (d × d) := WithLp.toLp 2 (Flagged.bellAmplitude X)

omit [DecidableEq d] in
private theorem pairing (A B : Mat d) : ⟪hs A, hs B⟫_ℂ = (Aᴴ*B).trace := by
  unfold hs
  rw [EuclideanSpace.inner_toLp_toLp, ← Flagged.bell_overlap]
  simp [dotProduct,mul_comm]

omit [DecidableEq d] in
private theorem hs_square (A : Mat d) : ‖hs A‖^2 = (Aᴴ*A).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, pairing]
  rfl

private theorem unitary_norm (u v : unitary (Mat d)) (A : Mat d) :
    ‖hs ((u : Mat d)*A*(v : Mat d))‖ = ‖hs A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [hs_square,Matrix.conjTranspose_mul]
  have left : (u : Mat d)ᴴ*(u : Mat d) = 1 := Unitary.coe_star_mul_self _
  have right : (v : Mat d)*(v : Mat d)ᴴ = 1 := Unitary.coe_mul_star_self _
  have rotate :
      (((v : Mat d)ᴴ*(Aᴴ*(u : Mat d)ᴴ))*((u : Mat d)*A*(v : Mat d))).trace =
        (Aᴴ*A).trace := by
    calc
      _ = ((v : Mat d)ᴴ*(Aᴴ*((u : Mat d)ᴴ*(u : Mat d))*A)*(v : Mat d)).trace := by
        congr 1; noncomm_ring
      _ = _ := by rw [left,Matrix.mul_one,Matrix.trace_mul_cycle,right,Matrix.one_mul]
  exact congrArg Complex.re rotate

/-- Right-boundary estimate for the weighted quantum shift test. Each of the
three phases is an arbitrary unitary. Only the tested factors are Hermitian. -/
theorem right_boundary_hs (X P Y : Mat d)
    (hX : X.IsHermitian) (hP : P.IsHermitian) (hY : Y.IsHermitian) (mass : (X^2).trace.re = 1)
    (u v w : unitary (Mat d)) :
    ‖(X*(u:Mat d)*(v:Mat d)*P*Y*(w:Mat d)*Y*P*(v:Mat d)).trace‖ ≤
      Real.sqrt ((Y^2*P^2*Y^2*P^2).trace.re) := by
  let R := Y*P
  let B := R*Rᴴ
  let T := Rᴴ*(w:Mat d)*R
  have hB : Bᴴ = B := by simp [B, Matrix.conjTranspose_mul]
  have hR : Rᴴ=P*Y := by simp only [R,Matrix.conjTranspose_mul,hP.eq,hY.eq]
  have hBnorm : ‖hs B‖ = Real.sqrt ((Y^2*P^2*Y^2*P^2).trace.re) := by
    have shape : B = Y*P^2*Y := by dsimp only [B]; rw [hR]; dsimp only [R]; noncomm_ring
    have tr : (B*B).trace = (Y^2*P^2*Y^2*P^2).trace := by
      calc
        _ = (Y*(P^2*Y^2*P^2)*Y).trace := by rw [shape]; congr 1; noncomm_ring
        _ = _ := by rw [Matrix.trace_mul_cycle]; congr 1; noncomm_ring
    rw [←Real.sqrt_sq (norm_nonneg (hs B)), hs_square, hB, tr]
  have hT : ‖hs T‖ ≤ ‖hs B‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let rotated := (w:Mat d)ᴴ*B*(w:Mat d)
    have tr : (Tᴴ*T).trace = (B*rotated).trace := by
      have adjT : Tᴴ = Rᴴ*(w:Mat d)ᴴ*R := by
        simp only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [adjT]
      calc
        _ = (Rᴴ*rotated*R).trace := by dsimp only [T,rotated,B]; congr 1; noncomm_ring
        _ = _ := Matrix.trace_mul_cycle _ _ _
    have cs := norm_inner_le_norm (𝕜:=ℂ) (hs B) (hs rotated)
    rw [pairing,hB] at cs
    rw [show ‖hs rotated‖ = ‖hs B‖ from unitary_norm (star w) w B] at cs
    rw [hs_square T,tr]
    exact (Complex.re_le_norm _).trans (cs.trans_eq (sq _).symm)
  have hXnorm : ‖hs X‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [hs_square, hX.eq, ←sq, one_pow] using mass
  have form : X*(u:Mat d)*(v:Mat d)*P*Y*(w:Mat d)*Y*P*(v:Mat d) =
      X*(((u*v:unitary (Mat d)):Mat d)*T*(v:Mat d)) := by
    dsimp only [T]
    rw [hR]
    change _ = X*(((u:Mat d)*(v:Mat d))*(P*Y*(w:Mat d)*(Y*P))*(v:Mat d))
    noncomm_ring
  have cs := norm_inner_le_norm (𝕜:=ℂ) (hs X) (hs (((u*v:unitary (Mat d)):Mat d)*T*(v:Mat d)))
  rw [pairing, hX.eq, hXnorm, one_mul, unitary_norm] at cs
  rw [form,←hBnorm]
  exact cs.trans hT

end Nonadditivity.SMFiniteShift
