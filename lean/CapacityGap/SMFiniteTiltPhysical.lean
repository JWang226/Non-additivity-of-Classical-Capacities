import CapacityGap.SMFiniteTiltCore
import CapacityGap.SMFiniteTiltAverage

/-! The finite collision gain on the actual mask channel, in bits.
Diagonalizing the reference state and restricting the twirl to the omitted
coordinates transports the diagonal estimate to an arbitrary mask. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Channels Entropy NonadditiveSingleWeight Finset
open scoped Matrix MatrixOrder ComplexOrder

private theorem twirl_gain {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * (U z : Mat d) = c • (U (y+z) : Mat d))
    (ρ : DensityMatrix d) (D K η : ℝ) (hD : 0 < D) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    let b := (KrausChannel.uniformUnitary U).output ρ
    let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).output ρ
    (Real.log D - b.vonNeumann)/Real.log 2 + ∑ j, gain p η K⁻¹ (collision (γ j) b) ≤
      Real.logb 2 (∑ t, Tilt.maskMass η t*(K⁻¹^(trueSites t).card*(D*maskScore U ρ.matrix (trueSites t)))) := by
  classical
  let b := (KrausChannel.uniformUnitary U).output ρ
  let V := Affinity.basis b
  let C := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) V
  let U' (y : Fin m → ZMod p) := star V * U y * V
  let X := C.symm ρ.matrix
  have coef (y : Fin m → ZMod p) : (U' y : Matrix d d ℂ) = C.symm (U y : Matrix d d ℂ) := rfl
  have hX : X.PosSemidef := by
    change ((V : Matrix d d ℂ)ᴴ*ρ.matrix*(V : Matrix d d ℂ)).PosSemidef
    exact ρ.positive.conjTranspose_mul_mul_same _
  have mul (y z : Fin m → ZMod p) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U' y : Matrix d d ℂ) * (U' z : Matrix d d ℂ) = c • (U' (y+z) : Matrix d d ℂ) := by
    obtain ⟨c,hc,he⟩ := hm y z
    refine ⟨c,hc,?_⟩
    rw [coef,coef,coef,← map_mul,he,map_smul]
  have cov (g : (Fin m → ZMod p) → (Fin m → ZMod p)) :
      (KrausChannel.uniformUnitary (fun x => U' (g x))).map X =
      C.symm ((KrausChannel.uniformUnitary (fun x => U (g x))).map ρ.matrix) := by
    simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,map_sum,map_smul,map_mul,coef,X,
      ← Matrix.star_eq_conjTranspose,map_star]
  have bc : C (Matrix.diagonal (fun i => (b.weights i:ℂ))) = b.matrix :=
    Affinity.spectral_weights b
  have ref : (KrausChannel.uniformUnitary U').map X = Matrix.diagonal (fun i => (b.weights i:ℂ)) := by
    have h0 := cov id
    change (KrausChannel.uniformUnitary U').map X = C.symm b.matrix at h0
    rwa [← bc,C.symm_apply_apply] at h0
  let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).output ρ
  have cmask (A : Finset (Fin m)) :
      (MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U').map X =
      C.symm ((MaskAction.conditionalChannel (fun i => decide (i ∈ A)) U).map ρ.matrix) :=
    cov (MaskAction.erase (fun i => decide (i ∈ A)))
  have tr (A : Matrix d d ℂ) : (C.symm A).trace = A.trace := by
    change (((V : Matrix d d ℂ)ᴴ * A) * (V : Matrix d d ℂ)).trace = _
    have cancel : (V : Matrix d d ℂ)*(V : Matrix d d ℂ)ᴴ = 1 := Unitary.coe_mul_star_self V
    rw [Matrix.trace_mul_cycle,cancel,Matrix.one_mul]
  have mscore (A : Finset (Fin m)) : maskScore U' X A = maskScore U ρ.matrix A := by
    dsimp only [maskScore]
    rw [cmask,←map_mul,tr]
  have eq (j : Fin m) : relativeSquare b.weights
      ((MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U').map X) =
      Affinity.collision (γ j) b := by
    rw [cmask]
    exact collision_in_eigenbasis (γ j) b
  have H := diagonal_core_gain U' mul X hX b.weights b.weights_nonneg b.weights_sum ref D K η hD hK hη hη'
  simp_rw [eq, mscore] at H
  simpa only [DensityMatrix.vonNeumann, Entropy.shannon, sub_neg_eq_add] using H

/-- The fixed-mask collision gain (S15) on a physical channel. The omitted
coordinates may be enumerated in any order and the input can have any rank. -/
theorem fixed_mask_gain {p m r : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d)*(U z : Mat d) = c • (U (y+z) : Mat d))
    (ρ : DensityMatrix d) (T : Fin m → Bool) (e : Fin r ≃ {i : Fin m // i ∉ trueSites T})
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) : FixedMaskGain U ρ T e K η := by
  let S := trueSites T
  let D := (Fintype.card d : ℝ)
  classical
  let V (y : Fin r → ZMod p) := U (ExteriorTwirl.extend S e y)
  have mv (y z : Fin r → ZMod p) : ∃ c : ℂ, Complex.normSq c = 1 ∧
      (V y : Matrix d d ℂ) * (V z : Matrix d d ℂ) = c • (V (y+z) : Matrix d d ℂ) := by
    simpa only [V,ExteriorTwirl.extend_add] using hm (ExteriorTwirl.extend S e y) (ExteriorTwirl.extend S e z)
  have lifted (t : Fin r → Bool) : (MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ =
      (MaskAction.conditionalChannel t V).output ρ :=
    Entropy.DensityMatrix.ext (ExteriorTwirl.conditional_map S e U t ρ.matrix)
  let z : Fin r → Bool := fun _ => false
  have emptyMask : ExteriorTwirl.liftMask S e z = (fun i => decide (i ∈ S)) := by
    funext i
    by_cases h : i ∈ S <;> simp [ExteriorTwirl.liftMask,z,h]
  have v0 : MaskAction.conditionalChannel z V = KrausChannel.uniformUnitary V := by
    have he (y : Fin r → ZMod p) : MaskAction.erase z y = y := by ext i; simp [MaskAction.erase,z]
    simp [MaskAction.conditionalChannel,he]
  have base : (KrausChannel.uniformUnitary V).output ρ = coreState U ρ S := by
    simpa only [v0,emptyMask,coreState] using (lifted z).symm
  have insertMask (j : Fin r) :
      ExteriorTwirl.liftMask S e (fun k => decide (k ∈ ({j}:Finset (Fin r)))) =
        (fun i => decide (i ∈ insert (e j).val S)) := by
    funext i
    by_cases h : i ∈ S
    · simp [ExteriorTwirl.liftMask,h]
    · have eq : e.symm ⟨i,h⟩ = j ↔ i = (e j).val := by
        rw [Equiv.symm_apply_eq]; exact Subtype.ext_iff
      simp [ExteriorTwirl.liftMask,h,eq]
  have adj (j : Fin r) : (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin r)))) V).output ρ =
      coreState U ρ (insert (e j).val S) := by
    simpa only [coreState,insertMask] using (lifted (fun k => decide (k ∈ ({j}:Finset (Fin r))))).symm
  have score (t : Fin r → Bool) : maskScore V ρ.matrix (trueSites t) =
      ((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity := by
    have hmask : (fun i => decide (i ∈ Finset.univ.filter (fun k => t k = true))) = t := by
      funext i
      cases h : t i <;> simp [h]
    dsimp only [maskScore, trueSites]
    rw [hmask,lifted]
    have h1 := congrArg Complex.re ((MaskAction.conditionalChannel t V).output ρ).trace_square_eq_purity
    exact h1
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have bound := twirl_gain V mv ρ D K η hD hK hη hη'
  dsimp only at bound
  simp_rw [base, adj, score] at bound
  exact bound

/-- The finite original-mask tilt (S16). A single radial Weyl moment
of the input controls its actual neighboring conditional states. -/
theorem original_mask_tilt {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d] (S : PhysicalSprinkling.System p m d)
    (ρ : DensityMatrix d) (hm : 0 < m) (r : (Fin m → Bool) → ℕ)
    (e : ∀ T, Fin (r T) ≃ {i : Fin m // i ∉ trueSites T})
    {k u l η slack : ℝ} (hk : 0 < k) (hu : 0 < u) (hu1 : u < 1)
    (hl : 0 < l) (hl1 : l < 1) (hη : 0 < η) (hη' : η ≤ 1/2)
    (rate : (p:ℝ)/k = 1 + ((p:ℝ)-1)*u)
    (contact : l = u*((p:ℝ)/k)/(1+((p:ℝ)-1)*u^2))
    (radial : ∑ v, u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*S.W v).trace ≤
      Real.exp ((m:ℝ)*(Real.log 2 * slack + Real.log (1+((p:ℝ)-1)*u^2)/2))) :
    let f := fun T => (Real.log (Fintype.card d)-(coreState S.U ρ (trueSites T)).vonNeumann)/Real.log 2
    let deficit := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2 + slack -
      (∑ T, Tilt.maskMass l T * f T)/m
    let G := fun T (j : Fin (r T)) => collision
      (coreState S.U ρ (insert ((e T) j).val (trueSites T))) (coreState S.U ρ (trueSites T))
    ((∑ T, Tilt.maskMass l T * ∑ j, k*G T j/p) / m)/(1-l) ≤
      k*(-Real.log (1-η)+Real.log 2*deficit/(1-l)) / Real.log (1+k*η/(1+((1-l)/l)*η)) := by
  apply original_mask_tilt_of_fixed_gain S ρ hm r e hk hu hu1 hl hl1 hη hη' rate contact radial
  intro T
  have hη1 : η < 1 := by linarith only [hη']
  have hμpos := add_pos_of_pos_of_nonneg hl (mul_nonneg (sub_nonneg.mpr hl1.le) hη.le)
  have hμ1 : l+(1-l)*η < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hl1) (sub_pos.mpr hη1)]
  exact fixed_mask_gain S.U S.mul ρ T (e T) _ η (reciprocalTilt_pos hu hu1 hμpos hμ1) hη hη1

end Nonadditivity.SMFiniteTilt
