import CapacityGap.CollisionAffinity

/-! The weighted Hilbert--Schmidt boundary estimate for a physical Weyl twirl. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Channels Finset
open scoped Matrix ComplexOrder

/-- Per-displacement weight resulting from the Bernoulli average of enlarged masks. -/
def phaseWeight {m : ℕ} (p : ℕ) [NeZero p] (η K : ℝ) (y : Fin m → ZMod p) : ℝ :=
  ∏ j, (1-η+η*(if y j=0 then (p:ℝ)/K else 0))

private theorem expand_weight {m p : ℕ} [NeZero p] (η K : ℝ) (score : (Fin m → ZMod p) → ℝ) :
    (∑ y, phaseWeight p η K y * score y) =
      ∑ b, Tilt.maskMass η b * (K⁻¹^(trueSites b).card *
        ∑ y, score (MaskAction.erase (fun i => decide (i ∈ trueSites b)) y)) := by
  let h := (p:ℝ)/K
  let hit (y : Fin m → ZMod p) (j : Fin m) := decide (y j=0)
  have product (y : Fin m → ZMod p) (b : Fin m → Bool) :
      (∏ i, (if b i then (if hit y i then h else 0) else 1)) =
      (if ∀ i ∈ trueSites b, y i=0 then h^(trueSites b).card else 0) := by
    by_cases ok : ∀ i ∈ trueSites b, y i = 0
    · rw [if_pos ok]
      have each (i : Fin m) : (if b i then (if hit y i then h else 0) else 1) =
          (if i ∈ trueSites b then h else 1) := by
        cases hb : b i
        · simp [trueSites, hb]
        · have hi : i ∈ trueSites b := by simp [trueSites,hb]
          simp [hi,hit,ok i hi]
      simp_rw [each]
      simp
    · rw [if_neg ok]
      push Not at ok
      obtain ⟨i,hi,hv⟩ := ok
      exact prod_eq_zero (mem_univ i) (by simp [hit,hv,(mem_filter.mp hi).2])
  have perMask (b : Fin m → Bool) :
      (∑ y, score y * ∏ i, (if b i then (if hit y i then h else 0) else 1)) =
      K⁻¹^(trueSites b).card * ∑ y, score (MaskAction.erase (fun i => decide (i ∈ trueSites b)) y) := by
    rw [erase_sum, ←mul_assoc, ←mul_pow, ←div_eq_inv_mul]
    simp_rw [product]
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    split <;> simp [h,mul_comm]
  rw [← show (∑ y, score y * ∏ i, (1+η*((if hit y i then h else 0)-1))) =
      ∑ y, phaseWeight p η K y * score y by
    apply sum_congr rfl
    intro y _
    rw [mul_comm]
    congr 1
    unfold phaseWeight
    apply prod_congr rfl
    intro j _
    simp only [hit, decide_eq_true_eq, h]
    ring]
  rw [←sprinkle_product]
  simp_rw [perMask]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A diagonal function of a fixed Hermitian matrix commutes with every
unitary which fixes that matrix. -/
private theorem phase_commutes (B : d → ℝ) (f : ℝ → ℂ) (V : unitary (Matrix d d ℂ))
    (fixed : (V : Matrix d d ℂ) * Matrix.diagonal (fun i => (B i:ℂ)) * (V : Matrix d d ℂ)ᴴ =
      Matrix.diagonal (fun i => (B i:ℂ))) :
    Commute (Matrix.diagonal (fun i => f (B i))) (V : Matrix d d ℂ) := by
  have comm := congrArg (fun M : Matrix d d ℂ => M*(V : Matrix d d ℂ)) fixed
  have unit : (V : Matrix d d ℂ)ᴴ*(V : Matrix d d ℂ)=1 := Unitary.coe_star_mul_self _
  dsimp only at comm
  rw [Matrix.mul_assoc _ (V : Matrix d d ℂ)ᴴ, unit, Matrix.mul_one] at comm
  ext i j : 1
  have entry := congrArg (fun M : Matrix d d ℂ => M i j) comm
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at entry ⊢
  by_cases eq : B j = B i
  · rw [eq,mul_comm]
  · have hz : (V : Matrix d d ℂ) i j = 0 := by
      have nz : (B j:ℂ) ≠ (B i:ℂ) := by exact_mod_cast eq
      apply (mul_eq_zero.mp (show ((V : Matrix d d ℂ) i j)*((B j:ℂ)-(B i:ℂ))=0 by
        rw [mul_sub,entry,mul_comm,sub_self])).resolve_right (sub_ne_zero.mpr nz)
    simp [hz]

private theorem phase_trace (X : Matrix d d ℂ) (herm : X.IsHermitian)
    (g : d → ℂ) (hg : ∀ i, ‖g i‖ ≤ 1) :
    (X*Matrix.diagonal g*X*(Matrix.diagonal g)ᴴ).trace.re ≤ (X*X).trace.re := by
  have hterm (i j : d) :
      (X i j*g j*X j i*star (g i)).re ≤ (X i j*X j i).re := by
    rw [←herm.apply j i]
    have prod : ‖g j‖ * ‖g i‖ ≤ 1 := (mul_le_mul (hg j) (hg i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have normalize : X i j*g j*star (X i j)*star (g i) =
        (X i j*star (X i j))*(g j*star (g i)) := by ring
    rw [normalize, show X i j*star (X i j) = (Complex.normSq (X i j):ℂ) from Complex.mul_conj _, Complex.re_ofReal_mul,Complex.ofReal_re]
    apply mul_le_of_le_one_right (Complex.normSq_nonneg _)
    exact (Complex.re_le_norm _).trans (by simpa using prod)
  have middle (i : d) : ((X*Matrix.diagonal g)*X) i i = ∑ j, X i j*g j*X j i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  simp only [Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, middle]
  simp only [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j

/-- Weighted phase perturbations can only decrease the expected masked
purity. The phase may be any contraction obtained as a function of the
full-twirl eigenvalues, including on their zero eigenspace. -/
theorem weighted_phase_bound {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i:ℂ)))
    (K η : ℝ) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1)
    (f : ℝ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let phase := Matrix.diagonal (fun i => f (b i))
    (Fintype.card (Fin m → ZMod p):ℝ)⁻¹ * ∑ y, phaseWeight p η K y *
        (ρ * phase * ((U y : Matrix d d ℂ)*ρ*(U y : Matrix d d ℂ)ᴴ) * phaseᴴ).trace.re ≤
      ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t)) := by
  classical
  intro F
  let N := (Fintype.card (Fin m → ZMod p):ℝ)
  let s (y : Fin m → ZMod p) := (ρ*F*translate U y ρ*Fᴴ).trace.re
  have fullComm (g : ℝ → ℂ) (y) : Commute (Matrix.diagonal fun i => g (b i)) (U y : Matrix d d ℂ) :=
    phase_commutes b g _ (by simpa only [←href] using conjugate_average U (translate_add U hmul) ρ y)
  have localBound (t : Fin m → Bool) :
      N⁻¹ * (∑ y, s (MaskAction.erase (fun i => decide (i ∈ trueSites t)) y)) ≤
        maskScore U ρ (trueSites t) := by
    let erase := MaskAction.erase (p:=p) (fun i => decide (i ∈ trueSites t))
    let V (y : Fin m → ZMod p) := U (erase y)
    let T := KrausChannel.uniformUnitary V
    let θ := T.map ρ
    let Z := F*θ*Fᴴ
    have summation : θ = (N⁻¹:ℂ) • ∑ y, translate V y ρ := by
      simp [θ,T,N,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,translate,Finset.smul_sum]
    have eqAdd (y z : Fin m → ZMod p) : erase (y+z) = erase y+erase z := by
      ext j
      by_cases hj : j ∈ trueSites t <;> simp [erase,MaskAction.erase,hj]
    have act (y z : Fin m → ZMod p) (M : Matrix d d ℂ) :
        translate V y (translate V z M) = translate V (y+z) M :=
      (translate_add U hmul _ _ M).trans (congrArg (fun a => translate U a M) (eqAdd y z).symm)
    have commuteZ (y : Fin m → ZMod p) : Commute Z (V y : Matrix d d ℂ) := by
      have inv := conjugate_average V act ρ y
      change (V y : Matrix d d ℂ)*θ*(V y : Matrix d d ℂ)ᴴ = θ at inv
      have h := congrArg (fun A : Matrix d d ℂ => A*(V y : Matrix d d ℂ)) inv
      dsimp only at h
      rw [Matrix.mul_assoc _ (V y : Matrix d d ℂ)ᴴ,
        show (V y : Matrix d d ℂ)ᴴ*(V y : Matrix d d ℂ) = 1 from Unitary.coe_star_mul_self _,Matrix.mul_one] at h
      have adj : Commute Fᴴ (V y : Matrix d d ℂ) := by
        simpa only [F,Matrix.diagonal_conjTranspose] using fullComm (fun x => star (f x)) (erase y)
      exact ((fullComm f (erase y)).mul_left h.symm).mul_left adj
    have fixed : T.adjointMap Z = Z := by
      have move (y) : Commute Z (T.kraus y) := (commuteZ y).smul_right _
      calc
        _ = (∑ y, (T.kraus y)ᴴ*T.kraus y)*Z := by
          simp only [KrausChannel.adjointMap,Finset.sum_mul]
          apply sum_congr rfl
          intro y _
          rw [Matrix.mul_assoc, (move y).eq, Matrix.mul_assoc]
        _ = Z := by rw [T.complete,Matrix.one_mul]
    have transfer := congrArg Complex.re (T.trace_duality ρ Z)
    rw [fixed] at transfer
    calc
      _ = (ρ*F*θ*Fᴴ).trace.re := by
        rw [summation]
        simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_smul,
          Matrix.trace_sum,smul_eq_mul,←Complex.ofReal_inv, Complex.re_ofReal_mul,Complex.re_sum]
        rfl
      _ = (θ*F*θ*Fᴴ).trace.re := by simpa only [Z,θ,Matrix.mul_assoc] using transfer.symm
      _ ≤ _ := phase_trace θ (T.map_posSemidef ρ hρ).isHermitian _ (fun i => hf (b i))
  change N⁻¹ * (∑ y, phaseWeight p η K y * s y) ≤ _
  rw [expand_weight,mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm N⁻¹, mul_left_comm N⁻¹]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (localBound t) (pow_nonneg (inv_nonneg.mpr hK.le) _))
    (prod_nonneg fun i _ => by cases t i <;> simp [hη.le,sub_nonneg.mpr hη'.le])

end Nonadditivity.SMFiniteTilt
