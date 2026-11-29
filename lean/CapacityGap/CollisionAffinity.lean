import CapacityGap.Collision
import CapacityGap.Affinity
import CapacityGap.MaskAffinity
import CapacityGap.ExteriorTwirl
import CapacityGap.MaskedPurity
import CapacityGap.MaskDerivative
import CapacityGap.MaskLipschitz
import CapacityGap.ContactIncrement
import CapacityGap.FlagEntropy
import QIT.Information.Renyi.RenyiDPI.HighAlpha

/-! The physical sandwiched collision trace in the conditional entropy bound. -/
noncomputable section
namespace Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

/-- Computing a whitened square in the eigenbasis of b gives exactly the
sandwiched collision trace used by the entropy and affinity inequalities. -/
theorem collision_in_eigenbasis {d : Type*} [Fintype d] [DecidableEq d]
    (a b : Entropy.DensityMatrix d) :
    relativeSquare b.weights
      ((Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (Affinity.basis b)).symm a.matrix) =
      Affinity.collision a b := by
  let C := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (Affinity.basis b)
  let r (i : d) := (Real.sqrt (Real.sqrt (b.weights i)))⁻¹
  let R := Matrix.diagonal (fun i => (r i : ℂ))
  let J := C R
  let H := Affinity.root a
  have tr (A : Matrix d d ℂ) : (C A).trace = A.trace := by
    dsimp only [C]
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  have hs : J*J = Affinity.invRoot b := by
    change C R * C R = C (Matrix.diagonal _)
    rw [← map_mul]
    congr 1
    rw [show R*R = Matrix.diagonal (fun i => (r i : ℂ)*(r i : ℂ)) from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    ext i
    change (r i:ℂ)*(r i:ℂ) = ↑((Real.sqrt (b.weights i))⁻¹)
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [← sq]
    simp only [r,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have ha : H*H = a.matrix := Affinity.root_sq a
  change ((R*C.symm a.matrix*R)*(R*C.symm a.matrix*R)).trace.re =
    ((H*Affinity.invRoot b*H)*(H*Affinity.invRoot b*H)).trace.re
  rw [← tr ((R*C.symm a.matrix*R)*(R*C.symm a.matrix*R))]
  simp only [map_mul,StarAlgEquiv.apply_symm_apply]
  change ((J*a.matrix*J)*(J*a.matrix*J)).trace.re = _
  rw [←ha, ←hs]
  let X := J*H
  let Y := H*J
  have xy : X*Y = J*(H*H)*J := by simp only [X,Y,Matrix.mul_assoc]
  have yx : Y*X = H*(J*J)*H := by simp only [X,Y,Matrix.mul_assoc]
  rw [←xy,←yx]
  have rotate : (X*Y)*(X*Y) = X*(Y*(X*Y)) := by simp only [Matrix.mul_assoc]
  rw [rotate,Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]

/-- The first-order lower bound for the actual conditional states. The reference
spectrum is assumed strictly positive. All shifts, singleton densities, and
collision traces are obtained from the same normalized input. -/
theorem physical_core_lower {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d)
    (hb : ∀ i, 0 < ((KrausChannel.uniformUnitary U).output ρ).weights i)
    (q : ℕ) (hq : 0 < q) (D K s : ℝ) (hD : 0 < D) (hK : 0 < K)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hslin : 0 ≤ 1-((p:ℝ)/K-2)*s) :
    let S (t : Fin m → Bool) := Finset.univ.filter (fun i => t i = true)
    let b := (KrausChannel.uniformUnitary U).output ρ
    let γ (j : Fin m) := (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U).output ρ
    let a := s*(1-((p:ℝ)/K-2)*s)
    let c := ((p:ℝ)/K-1)*s^2*(m:ℝ)
    (∑ i, b.weights i*Real.log (D*b.weights i)) - 2*q +
      a*(∑ j, (Affinity.collision (γ j) b/K-1)) - c - a*(m:ℝ)*(6*(p:ℝ)^2/q)/K ≤
      Real.log (∑ t : Fin m → Bool, Tilt.maskMass s t*(K⁻¹^(S t).card*(D*maskScore U ρ.matrix (S t)))) := by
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
  have dom0 (j : Fin m) : (γ j).matrix ≤ (p:ℝ) • b.matrix := by
    let e : Fin m → Bool := fun _ => false
    have hh := MaskAffinity.adjacent_domination U e j ρ
    have zero : MaskAction.conditionalChannel e U = KrausChannel.uniformUnitary U := by
      have hword (y : Fin m → ZMod p) : MaskAction.erase e y = y := by ext i; simp [MaskAction.erase,e]
      simp [MaskAction.conditionalChannel,hword]
    have mask : Function.update e j true = (fun i => decide (i ∈ ({j}:Finset (Fin m)))) := by
      ext i
      by_cases hi : i = j
      · subst i; simp
      · simp [hi,e]
    simpa only [zero,mask] using hh
  have dom (j : Fin m) : (MaskAction.conditionalChannel (fun i => decide (i ∈ ({j}:Finset (Fin m)))) U').map X ≤
      Matrix.diagonal (fun i => (((p:ℝ)*b.weights i:ℝ):ℂ)) := by
    rw [cmask]
    change C.symm (γ j).matrix ≤ _
    have cp : C.symm (γ j).matrix ≤ C.symm ((p:ℝ) • b.matrix) := by
      apply Matrix.le_iff.mpr
      change (((V : Matrix d d ℂ)ᴴ * _ * (V : Matrix d d ℂ)) -
        ((V : Matrix d d ℂ)ᴴ * _ * (V : Matrix d d ℂ))).PosSemidef
      simpa only [Matrix.mul_sub,Matrix.sub_mul] using (Matrix.le_iff.mp (dom0 j)).conjTranspose_mul_mul_same (V : Matrix d d ℂ)
    rw [← bc] at cp
    have sm : C.symm ((p:ℝ) • C (Matrix.diagonal (fun i => (b.weights i : ℂ)))) =
        Matrix.diagonal (fun i => (((p:ℝ)*b.weights i:ℝ):ℂ)) := by
      have sr (M : Matrix d d ℂ) : (p:ℝ) • M = (p:ℂ) • M := by
        ext i j
        simp [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
      rw [sr,map_smul,C.symm_apply_apply]
      ext i k
      by_cases h : i=k <;> simp [Matrix.diagonal,h]
    rwa [sm] at cp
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
  have H := core_collision_lower U' mul X hX b.weights hb b.weights_sum ref q hq D K s hD hK hs hs' hslin dom
  dsimp only at H
  simp_rw [eq,mscore] at H
  exact H


/-- A finite random-unitary channel preserves positive definiteness. This
supplies the positive reference spectrum in the physical collision bound. -/
theorem positive_twirl {d I : Type*} [Fintype d] [DecidableEq d] [Fintype I] [Nonempty I]
    (U : I → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d) (hρ : ρ.matrix.PosDef) :
    ∀ i, 0 < ((KrausChannel.uniformUnitary U).output ρ).weights i := by
  have mat : ((KrausChannel.uniformUnitary U).map ρ.matrix).PosDef := by
    rw [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map]
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro k _
    apply Matrix.PosDef.smul
    · exact hρ.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit Unitary.isUnit_coe)
    · exact_mod_cast (show (0:ℝ) < 1/(Fintype.card I:ℝ) by positivity)
  intro i
  exact mat.eigenvalues_pos i

/-- A uniform bound on a finite averaged output entropy deficit extends from
positive-definite inputs to all density matrices at the same blocklength.
The approximation sequence and its rate may depend on the input. -/
theorem entropy_bound_of_full_rank {d I F : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype I] [Fintype F] (T : F → KrausChannel d d I) (w : F → ℝ) (B R : ℝ)
    (hf : ∀ ρ : Entropy.DensityMatrix d, ρ.matrix.PosDef →
      (∑ f, w f*(B-((T f).output ρ).vonNeumann)) ≤ R) (ρ : Entropy.DensityMatrix d) :
    (∑ f, w f*(B-((T f).output ρ).vonNeumann)) ≤ R := by
  classical
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (n:ℝ)+1 by positivity)).2
    simp
  let μ := QIT.State.maximallyMixed d
  let r (n : ℕ) := QIT.State.regularizedWithState (FlagEntropy.toState ρ) μ (ε n) (hε n).le (hε1 n)
  let a (n : ℕ) : Entropy.DensityMatrix d := ⟨(r n).matrix,(r n).pos,(r n).trace_eq_one⟩
  have hp (n : ℕ) : (a n).matrix.PosDef := QIT.State.regularizedWithState_posDef_of_noise
    _ _ QIT.State.maximallyMixed_posDef (hε n).le (hε1 n) (hε n)
  have h1 : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Filter.Tendsto (fun n => (ε n : ℂ)) Filter.atTop (nhds 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp h1
  have hleft : Filter.Tendsto (fun n => (((1:ℝ)-ε n : ℝ):ℂ)) Filter.atTop (nhds (1:ℂ)) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,sub_zero] using
      ((tendsto_const_nhds (x := (1:ℂ))).sub hc)
  have hm : Filter.Tendsto (fun n => (a n).matrix) Filter.atTop (nhds ρ.matrix) := by
    convert (hleft.smul_const ρ.matrix).add (hc.smul_const μ.matrix) using 1
    simp
  have hstate (f : F) : Filter.Tendsto (fun n => FlagEntropy.toState ((T f).output (a n))) Filter.atTop
      (nhds (FlagEntropy.toState ((T f).output ρ))) := by
    apply (QIT.State.isEmbedding_matrix.tendsto_nhds_iff).2
    exact ((LinearMap.continuous_of_finiteDimensional (T f).linearMap).tendsto ρ.matrix).comp hm
  have he (f : F) : Filter.Tendsto (fun n => ((T f).output (a n)).vonNeumann) Filter.atTop
      (nhds ((T f).output ρ).vonNeumann) := by
    have h := ((QIT.State.vonNeumann_continuous.tendsto (FlagEntropy.toState ((T f).output ρ))).comp (hstate f)).mul_const (Real.log 2)
    simpa only [Function.comp_apply,FlagEntropy.toState_entropy] using h
  have hall := tendsto_finsetSum (Finset.univ : Finset F) (fun f _ =>
    (Filter.Tendsto.const_mul (w f) ((tendsto_const_nhds (x := B)).sub (he f))))
  exact le_of_tendsto' hall (fun n => hf (a n) (hp n))

/-- The actual Kraus output associated with an arbitrary retained coordinate set. -/
def coreState {d : Type*} [Fintype d] [DecidableEq d] {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) : Entropy.DensityMatrix d :=
  (MaskAction.conditionalChannel (fun i => decide (i ∈ S)) U).output ρ

/-- The physical tilted purity after independently sprinkling only outside S. -/
def exteriorMoment {d : Type*} [Fintype d] [DecidableEq d] {m r p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (D K s : ℝ) : ℝ :=
  ∑ t : Fin r → Bool, Tilt.maskMass s t * (K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity))

/-- Local unbinned lower bound for every actual core subset, transporting the
exterior reduction into both adjacent conditional states and the perturbed purity. -/
theorem fixed_core_lower {d : Type*} [Fintype d] [DecidableEq d] {m r p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) (hρ : ρ.matrix.PosDef) (S : Finset (Fin m))
    (e : Fin r ≃ {i : Fin m // i ∉ S}) (q : ℕ) (hq : 0 < q) (D K s : ℝ)
    (hD : 0 < D) (hK : 0 < K) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hslin : 0 ≤ 1-((p:ℝ)/K-2)*s) :
    let b := coreState U ρ S
    let a := s*(1-((p:ℝ)/K-2)*s)
    let c := ((p:ℝ)/K-1)*s^2*(r:ℝ)
    Real.log D - b.vonNeumann - 2*q +
      a*(∑ j : Fin r, (Affinity.collision (coreState U ρ (insert (e j).val S)) b/K-1)) - c -
      a*(r:ℝ)*(6*(p:ℝ)^2/q)/K ≤ Real.log (exteriorMoment U ρ S e D K s) := by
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
  let b := coreState U ρ S
  have ent : (∑ i, b.weights i*Real.log (D*b.weights i)) = Real.log D - b.vonNeumann := by
    have hpos := positive_twirl V ρ hρ
    rw [base] at hpos
    have eq (i : d) : Real.log (D*b.weights i) = Real.log D + Real.log (b.weights i) :=
      Real.log_mul hD.ne' (hpos i).ne'
    simp only [eq,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,
      b.weights_sum,one_mul,Entropy.DensityMatrix.vonNeumann,Entropy.shannon,sub_neg_eq_add]
  have score (t : Fin r → Bool) : maskScore V ρ.matrix (Finset.univ.filter (fun i => t i = true)) =
      ((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity := by
    have hmask : (fun i => decide (i ∈ Finset.univ.filter (fun k => t k = true))) = t := by
      funext i
      cases h : t i <;> simp [h]
    dsimp only [maskScore]
    rw [hmask,lifted]
    have h1 := congrArg Complex.re ((MaskAction.conditionalChannel t V).output ρ).trace_square_eq_purity
    exact h1
  have hh := physical_core_lower V mv ρ (positive_twirl V ρ hρ) q hq D K s hD hK hs hs' hslin
  dsimp only at hh
  simp_rw [base,adj,score] at hh
  change _ ≤ Real.log (exteriorMoment U ρ S e D K s) at hh
  rw [ent] at hh
  exact hh

/-- The tilted physical score is strictly positive, including empty exteriors. -/
theorem exteriorMoment_pos {d : Type*} [Fintype d] [DecidableEq d] {m r p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) {D K s : ℝ}
    (hD : 0 < D) (hK : 0 < K) (hs : 0 ≤ s) (hs' : s < 1) :
    0 < exteriorMoment U ρ S e D K s := by
  let t0 : Fin r → Bool := fun _ => false
  let term (t : Fin r → Bool) := Tilt.maskMass s t * (K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity))
  have hfactor (t : Fin r → Bool) : 0 < K⁻¹ ^ (Finset.univ.filter (fun i => t i = true)).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask S e t) U).output ρ).purity) :=
    mul_pos (pow_pos (inv_pos.mpr hK) _) (mul_pos hD ((MaskAction.conditionalChannel _ U).output ρ).purity_pos)
  have hu (t : Fin r → Bool) : 0 ≤ Tilt.maskMass s t :=
    Finset.prod_nonneg (fun i _ => by cases t i <;> simp [hs,hs'.le])
  have h0 : 0 < Tilt.maskMass s t0 := by simpa [Tilt.maskMass,t0] using pow_pos (sub_pos.mpr hs') r
  exact (mul_pos h0 (hfactor t0)).trans_le (Finset.single_le_sum (s := Finset.univ) (f := term)
    (fun t _ => mul_nonneg (hu t) (hfactor t).le) (Finset.mem_univ t0))

/-- The integrated conditional collision estimate. The same input and the same
projective displacement family are used at every core and every singleton. An
upper bound on the tilted physical moment is the sole global estimate needed. -/
theorem integrated_collision_upper {d C : Type*} [Fintype d] [DecidableEq d] [Fintype C]
    {m p : ℕ} [NeZero p] (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) (hρ : ρ.matrix.PosDef)
    (S : C → Finset (Fin m)) (r : C → ℕ) (e : ∀ x, Fin (r x) ≃ {i : Fin m // i ∉ S x})
    (w shift : C → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (q : ℕ) (hq : 0 < q) (D K s : ℝ) (hD : 0 < D) (hK : 0 < K)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hslin : 0 ≤ 1-((p:ℝ)/K-2)*s) {B : ℝ}
    (hglobal : Real.log (∑ x, w x*(Real.exp (shift x)*exteriorMoment U ρ (S x) (e x) D K s)) ≤ B) :
    let a := s*(1-((p:ℝ)/K-2)*s)
    let b (x : C) := coreState U ρ (S x)
    let γ (x : C) (j : Fin (r x)) := coreState U ρ (insert ((e x) j).val (S x))
    a*(∑ x, w x*(∑ j : Fin (r x), (Affinity.collision (γ x j) (b x)/K - 1))) ≤
      B - (∑ x, w x*(shift x + (Real.log D - (b x).vonNeumann))) + 2*q +
        (((p:ℝ)/K-1)*s^2 + a*(6*(p:ℝ)^2/q)/K) * (∑ x, w x*(r x : ℝ)) := by
  let E (x : C) := exteriorMoment U ρ (S x) (e x) D K s
  let a := s*(1-((p:ℝ)/K-2)*s)
  let f (x : C) := Real.log D - (coreState U ρ (S x)).vonNeumann
  let T (x : C) := ∑ j : Fin (r x), (Affinity.collision
    (coreState U ρ (insert ((e x) j).val (S x))) (coreState U ρ (S x))/K - 1)
  let k := ((p:ℝ)/K-1)*s^2 + a*(6*(p:ℝ)^2/q)/K
  have hE (x : C) : 0 < E x := exteriorMoment_pos U ρ (S x) (e x) hD hK hs (by linarith)
  have hlocal (x : C) : shift x + f x - 2*q + a*T x - k*(r x : ℝ) ≤ Real.log (Real.exp (shift x)*E x) := by
    have H := fixed_core_lower U hm ρ hρ (S x) (e x) q hq D K s hD hK hs hs' hslin
    change f x - 2*q + a*T x - _ - _ ≤ Real.log (E x) at H
    rw [Real.log_mul (Real.exp_pos _).ne' (hE x).ne',Real.log_exp]
    dsimp only [k]
    calc
      _ = shift x + (f x - 2*q + a*T x - (((p:ℝ)/K-1)*s^2*(r x:ℝ)) -
          a*(r x:ℝ)*(6*(p:ℝ)^2/q)/K) := by ring
      _ ≤ _ := by linarith only [H]
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := fun x => Real.exp (shift x)*E x)
    (fun x _ => hw x) hw1 (fun x _ => mul_pos (Real.exp_pos _) (hE x))
  simp only [smul_eq_mul] at jensen
  have total := (Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (hlocal x) (hw x))).trans (jensen.trans hglobal)
  have collapse :
      (∑ x, w x*(shift x + f x - 2*q + a*T x - k*(r x:ℝ))) =
      (∑ x, w x*(shift x+f x)) - 2*q + a*(∑ x,w x*T x) - k*(∑ x,w x*(r x:ℝ)) := by
    simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      mul_left_comm (w _) a,mul_left_comm (w _) k,←Finset.mul_sum,←Finset.sum_mul,hw1,one_mul]
  rw [collapse] at total
  change a*(∑ x,w x*T x) ≤ B - (∑ x, w x*(shift x+f x)) + 2*q + k*(∑ x,w x*(r x:ℝ))
  linarith only [total]


/-- Independent sprinkling gives the same conditional law on the true exterior
when all interior coin flips are summed out. The identity is valid also for
signed symbolic parameters. -/
theorem exterior_bernoulli {m r : ℕ} (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S})
    (s : ℝ) (f : (Fin r → Bool) → ℝ) :
    (∑ b : Fin m → Bool, Tilt.maskMass s b * f (fun j => b (e j).val)) =
      ∑ x : Fin r → Bool, Tilt.maskMass s x*f x := by
  classical
  let split := (Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ S) (fun _ => Bool)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr e.symm (Equiv.refl Bool)))
  let b (a : S → Bool) (x : Fin r → Bool) := split.symm (a,x)
  have hin (a : S → Bool) (x : Fin r → Bool) (i : S) : b a x i = a i := by
    simp [b,split,Equiv.piEquivPiSubtypeProd,i.property]
  have hout (a : S → Bool) (x : Fin r → Bool) (j : Fin r) : b a x (e j).val = x j := by
    simp [b,split,Equiv.piEquivPiSubtypeProd,(e j).property]
  let g (v : Bool) := if v then s else 1-s
  have inside (a : S → Bool) (x : Fin r → Bool) : Tilt.maskMass s (b a x) =
        (∏ i : S, g (a i))*Tilt.maskMass s x := by
    change (∏ i, g (b a x i)) = (∏ i : S, g (a i)) * ∏ j, g (x j)
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m => i ∈ S)]
    simp_rw [hin]
    rw [←e.prod_comp (fun k => g (b a x k.val))]
    simp only [hout]
    rw [Subsingleton.elim (Subtype.fintype (fun i : Fin m => i ∈ S)) (Finset.Subtype.fintype S)]
  have m1 : (∑ a : S → Bool, ∏ i, g (a i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : S) (v : Bool) => g v)]
    simp [g]
  rw [←split.symm.sum_comp (fun y => Tilt.maskMass s y*f (fun j => y (e j).val)),Fintype.sum_prod_type]
  change (∑ a : S → Bool, ∑ x : Fin r → Bool, Tilt.maskMass s (b a x)*f (fun j => b a x (e j).val)) = _
  simp_rw [inside,hout,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,m1,one_mul]


/-- The retained sites of a Boolean mask. -/
def trueSites {m : ℕ} (b : Fin m → Bool) := Finset.univ.filter (fun i => b i = true)

/-- Penalty for replacing a mask by a completed supermask. -/
def completionShift {m : ℕ} (p : ℕ) (K : ℝ) (T C : Finset (Fin m)) : ℝ :=
  -(T.card:ℝ)*Real.log K - ((C.card-T.card:ℕ):ℝ)*Real.log ((p:ℝ)*K)

/-- Source and singleton-refined maps use the same actual input at every
perturbed mask. This is the pointwise comparison behind the completion cost. -/
theorem tilted_completion {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) {T C : Finset (Fin m)} (hTC : T ⊆ C) (A : Finset (Fin m))
    {D K : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K) :
    Real.exp (completionShift p K T C) *
      (K⁻¹ ^ (A \ C).card * (D*(coreState U ρ (A ∪ C)).purity)) ≤
        K⁻¹ ^ (A ∪ T).card * (D*(coreState U ρ (A ∪ T)).purity) := by
  let n := C.card-T.card
  have hp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hpp : (0:ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have s1 := Finset.card_sdiff_add_card A C
  have s2 := Finset.card_sdiff_add_card A T
  have s3 : (A \ C).card ≤ (A \ T).card := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl A) hTC)
  have s4 := Finset.card_le_card hTC
  have hsub : A ∪ T ⊆ A ∪ C := Finset.union_subset_union_right hTC
  have d1 : (A∪C).card - (A∪T).card ≤ n := by dsimp [n]; omega
  have d2 : (A∪T).card ≤ T.card + n + (A \ C).card := by
    have h := Finset.card_le_card hsub
    dsimp [n]; omega
  have score (L : Finset (Fin m)) : maskScore U ρ.matrix L = (coreState U ρ L).purity :=
    congrArg Complex.re (coreState U ρ L).trace_square_eq_purity
  have upper := completion_purity_cost U hm ρ.matrix ρ.positive hsub
  simp_rw [score] at upper
  have factor : Real.exp (completionShift p K T C)*K⁻¹ ^ (A \ C).card * (p:ℝ)^n =
      K⁻¹^(T.card+n+(A \ C).card) := by
    have eq : completionShift p K T C = -((T.card:ℝ)*Real.log K + (n:ℝ)*Real.log ((p:ℝ)*K)) := by
      dsimp [completionShift,n]; ring
    rw [eq,Real.exp_neg,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log hk,Real.exp_log (mul_pos hpp hk),mul_pow]
    simp only [pow_add,inv_pow,mul_inv_rev]
    field_simp [hpp.ne',hk.ne']
  have g := upper.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp d1) (coreState U ρ (A ∪ T)).purity_pos.le)
  calc
    _ ≤ Real.exp (completionShift p K T C) * (K⁻¹ ^ (A \ C).card*(D*((p:ℝ)^n*(coreState U ρ (A ∪ T)).purity))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g hD)
        (pow_nonneg (inv_nonneg.mpr hk.le) _)) (Real.exp_pos _).le
    _ = K⁻¹^(T.card+n+(A \ C).card)*(D*(coreState U ρ (A ∪ T)).purity) := by rw [←factor]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (inv_nonneg.mpr hk.le) (inv_le_one_of_one_le₀ hK) d2)
      (mul_nonneg hD (coreState U ρ (A∪T)).purity_pos.le)

/-- The integrated tilted moment on arbitrary completed cores is bounded by
the true Bernoulli tilted purity at the sprinkled parameter. -/
theorem true_tilted_moment {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) (C : (Fin m → Bool) → Finset (Fin m))
    (r : (Fin m → Bool) → ℕ) (e : ∀ b, Fin (r b) ≃ {i : Fin m // i ∉ C b})
    (hC : ∀ b, trueSites b ⊆ C b) {D K l s : ℝ} (hD : 0 ≤ D) (hK : 1 ≤ K)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (∑ b : Fin m → Bool, Tilt.maskMass l b *
      (Real.exp (completionShift p K (trueSites b) (C b))*exteriorMoment U ρ (C b) (e b) D K s)) ≤
      (∑ x : Fin m → Bool, Tilt.maskMass (l+(1-l)*s) x *
        (K⁻¹ ^ (trueSites x).card*(D*((MaskAction.conditionalChannel x U).output ρ).purity))) := by
  classical
  let f (x : Fin m → Bool) := K⁻¹ ^ (trueSites x).card*(D*((MaskAction.conditionalChannel x U).output ρ).purity)
  have union := MaskDerivative.mean_union f l s
  change (∑ b : Fin m → Bool, Tilt.maskMass l b * ∑ a : Fin m → Bool, Tilt.maskMass s a*f (fun i => b i || a i)) =
      ∑ x : Fin m → Bool, Tilt.maskMass (l+(1-l)*s) x * f x at union
  rw [← union]
  have pos {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (b : Fin m → Bool) : 0 ≤ Tilt.maskMass t b :=
    Finset.prod_nonneg (fun j _ => by cases b j <;> simp [ht,ht1])
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (pos hl hl1 b)
  let lift (a : Fin m → Bool) := fun j : Fin (r b) => a ((e b) j).val
  let val (z : Fin (r b) → Bool) := K⁻¹^(trueSites z).card *
    (D*((MaskAction.conditionalChannel (ExteriorTwirl.liftMask (C b) (e b) z) U).output ρ).purity)
  have marginal : exteriorMoment U ρ (C b) (e b) D K s = ∑ a, Tilt.maskMass s a*val (lift a) :=
    (exterior_bernoulli (C b) (e b) s val).symm
  rw [marginal,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pos hs hs1 a)
  have card : (trueSites (lift a)).card = (trueSites a \ C b).card := by
    refine Finset.card_bij' (fun i _ => ((e b) i).val) (fun i hi => (e b).symm ⟨i,(Finset.mem_sdiff.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨by simpa [trueSites,lift] using hi,((e b) i).property⟩
    · intro i hi
      simpa [trueSites,lift] using (Finset.mem_sdiff.mp hi).1
    · intro i hi
      simp
    · intro i hi
      simp
  have m1 : ExteriorTwirl.liftMask (C b) (e b) (lift a) =
      (fun i => decide (i ∈ trueSites a ∪ C b)) := by
    ext i
    by_cases hi : i ∈ C b <;> simp [ExteriorTwirl.liftMask,trueSites,lift,hi]
  have m2 : (fun i => b i || a i) = (fun i => decide (i ∈ trueSites a ∪ trueSites b)) := by
    ext i
    cases hb : b i <;> cases ha : a i <;> simp [trueSites,hb,ha]
  have sites : trueSites (fun i => b i || a i) = trueSites a ∪ trueSites b := by
    ext i
    cases hb : b i <;> cases ha : a i <;> simp [trueSites,hb,ha]
  have step := tilted_completion U hm ρ (hC b) (trueSites a) hD hK
  change Real.exp _*(K⁻¹^_ * (D*((MaskAction.conditionalChannel _ U).output ρ).purity)) ≤ f _
  dsimp only [f]
  rw [card,m1,sites,m2]
  exact step

/-- Tilting a Bernoulli site by K⁻¹ changes its retention probability and
contributes one common scalar normalization factor. -/
theorem exact_tilted_purity {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
    (hcard : Fintype.card L = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
    (supp : L → Finset (Fin m))
    (hmask : ∀ t j, ((σ t).matrix * W j).trace =
      if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)
    {v K : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (hK : 0 < K) :
    let x := 1-v+v/K
    let w := (v/K)/x
    (∑ t, Tilt.maskMass v t * (K⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity))) =
      x^m * ∑ j, w^(supp j).card*Complex.normSq (ρ.matrix*W j).trace := by
  classical
  let x := 1-v+v/K
  let w := (v/K)/x
  let a (j : L) := Complex.normSq (ρ.matrix*W j).trace
  have hx : 0 < x := add_pos_of_pos_of_nonneg (sub_pos.mpr hv') (div_nonneg hv hK.le)
  have h1 : x*w = v/K := by dsimp [w]; field_simp
  have h0 : x*(1-w) = 1-v := by dsimp [x] at *; rw [mul_sub,mul_one,h1]; ring
  have prob (t : Fin m → Bool) : Tilt.maskMass v t * K⁻¹^(trueSites t).card = x^m*Tilt.maskMass w t := by
    have pw : (∏ i, if t i then K⁻¹ else 1) = K⁻¹^(trueSites t).card := by
      simp [trueSites,Finset.prod_ite]
    rw [←pw]
    unfold Tilt.maskMass
    rw [← Finset.prod_mul_distrib]
    have constant : (∏ _i : Fin m, x) = x^m := by simp
    rw [←constant, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases t i <;> simp [h0,h1,div_eq_mul_inv]
  have purity (t : Fin m → Bool) : (Fintype.card d:ℝ)*(σ t).purity =
      ∑ j, (if ∀ i ∈ supp j, t i = true then (1:ℝ) else 0) * a j := by
    rw [MaskedPurity.parseval W hcard horth]
    apply Finset.sum_congr rfl
    intro j _
    rw [hmask]
    split <;> simp [a]
  change _ = x^m*_
  simp_rw [←mul_assoc (Tilt.maskMass v _) (K⁻¹^_),prob,purity,mul_assoc (x^m)]
  rw [←Finset.mul_sum]
  exact congrArg (x^m * ·) (Tilt.averagedMaskedScore w supp a)

/-- At the tangency point the exact radial log moment has zero linear term.
The bound is stated in a form usable with all finite error budgets. -/
theorem stationary_tilt (k u v : ℝ) (hk : 0 ≤ k) (hu : 0 < u) :
    let K := 1+k*u
    let l := u*K/(1+k*u^2)
    let A := (1-1/K)^2+k/K^2
    Real.log ((1-v+v/K)^2+k*(v/K)^2)/2 ≤
      -(Real.log (1+k*u^2))/2 + A*(1+k*u^2)*(v-l)^2/2 := by
  let K := 1+k*u
  let l := u*K/(1+k*u^2)
  let A := (1-1/K)^2+k/K^2
  let H := 1+k*u^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have eq : (1-v+v/K)^2+k*(v/K)^2 = (1+A*H*(v-l)^2)/H := by
    dsimp [A,K,H,l] at *
    field_simp
    ring
  have hpos : 0 < 1+A*H*(v-l)^2 := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  change Real.log ((1-v+v/K)^2+k*(v/K)^2)/2 ≤ -(Real.log H)/2 + A*H*(v-l)^2/2
  rw [eq,Real.log_div hpos.ne' hH.ne']
  linarith

/-- A physical tilted-moment estimate directly from the radial Weyl-moment
bound. The scalar stationarity lemma applies to its explicit quadratic. -/
theorem radial_tilt_upper {m : ℕ} {d L : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    [Fintype L] [Nonempty L] [DecidableEq L] (W : L → Matrix d d ℂ)
    (hcard : Fintype.card L = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (ρ : Entropy.DensityMatrix d) (σ : (Fin m → Bool) → Entropy.DensityMatrix d)
    (supp : L → Finset (Fin m))
    (hmask : ∀ t j, ((σ t).matrix * W j).trace =
      if ∀ i ∈ supp j, t i = true then (ρ.matrix * W j).trace else 0)
    {v K k η : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (hK : 0 < K) (hk : 0 ≤ k)
    (hrad : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (∑ j, z^(supp j).card*Complex.normSq (ρ.matrix*W j).trace) ≤ Real.exp ((m:ℝ)*(η+Real.log (1+k*z^2)/2))) :
    Real.log (∑ t, Tilt.maskMass v t*(K⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity))) ≤
      (m:ℝ)*(η+Real.log ((1-v+v/K)^2+k*(v/K)^2)/2) := by
  let x := 1-v+v/K
  let w := (v/K)/x
  let M := ∑ j, w^(supp j).card*Complex.normSq (ρ.matrix*W j).trace
  have hx : 0 < x := add_pos_of_pos_of_nonneg (sub_pos.mpr hv') (div_nonneg hv hK.le)
  have hw : 0 ≤ w := div_nonneg (div_nonneg hv hK.le) hx.le
  have hw1 : w ≤ 1 := (div_le_one hx).2 (by dsimp [x]; linarith)
  have hM := hrad w hw hw1
  have hwx : w*x = v/K := by dsimp [w]; field_simp
  have H := exact_tilted_purity W hcard horth ρ σ supp hmask hv hv' hK
  change _ = x^m*M at H
  have hj : (∑ t, Tilt.maskMass v t*(K⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity))) > 0 := by
    let z : Fin m → Bool := fun _ => false
    have pos (t : Fin m → Bool) : 0 ≤ Tilt.maskMass v t*(K⁻¹^(trueSites t).card*((Fintype.card d:ℝ)*(σ t).purity)) := by
      have prob : 0 ≤ Tilt.maskMass v t := Finset.prod_nonneg (fun i _ => by cases t i <;> simp [hv,hv'.le])
      exact mul_nonneg prob (mul_nonneg (pow_nonneg (inv_nonneg.mpr hK.le) _) (mul_nonneg (Nat.cast_nonneg _) (σ t).purity_pos.le))
    have single : 0 < Tilt.maskMass v z*(K⁻¹^(trueSites z).card*((Fintype.card d:ℝ)*(σ z).purity)) := by
      have ep : 0 < Tilt.maskMass v z := by simpa [Tilt.maskMass,z] using pow_pos (sub_pos.mpr hv') m
      exact mul_pos ep (mul_pos (pow_pos (inv_pos.mpr hK) _) (mul_pos (by exact_mod_cast Fintype.card_pos) (σ z).purity_pos))
    exact single.trans_le (Finset.single_le_sum (fun t _ => pos t) (Finset.mem_univ z))
  rw [H] at hj ⊢
  have hmPos : 0 < M := pos_of_mul_pos_right hj (pow_nonneg hx.le _)
  have hlog := Real.log_le_log hmPos hM
  rw [Real.log_exp] at hlog
  rw [Real.log_mul (pow_pos hx _).ne' hmPos.ne',Real.log_pow]
  have split : (1-v+v/K)^2+k*(v/K)^2 = x^2*(1+k*w^2) := by change x^2+k*(v/K)^2=_ ; rw [←hwx]; ring
  have hpos : 0 < 1+k*w^2 := by positivity
  rw [split,Real.log_mul (pow_pos hx _).ne' hpos.ne',Real.log_pow]
  push_cast
  nlinarith only [hlog]

/-- Integrated collision converse for one genuine projective family. The
global hypothesis is a radial bound on its Weyl coefficients. Everything
from sprinkling to completion, both mask laws and all singleton densities,
is obtained from the same projective action and the same input. -/
theorem weyl_collision_upper {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d^2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v)
    (ρ : Entropy.DensityMatrix d) (hρ : ρ.matrix.PosDef)
    (C : (Fin m → Bool) → Finset (Fin m)) (r : (Fin m → Bool) → ℕ)
    (e : ∀ t, Fin (r t) ≃ {i : Fin m // i ∉ C t}) (hC : ∀ t, trueSites t ⊆ C t)
    {q : ℕ} (hq : 0 < q) {K k l s η : ℝ} (hK : 1 ≤ K) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hl1 : l < 1) (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hslin : 0 ≤ 1-((p:ℝ)/K-2)*s)
    (hrad : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (∑ j, z^(Finset.univ.filter (fun i => j i ≠ 0)).card*Complex.normSq (ρ.matrix*W j).trace) ≤
        Real.exp ((m:ℝ)*(η+Real.log (1+k*z^2)/2))) :
    let a := s*(1-((p:ℝ)/K-2)*s)
    let v := l+(1-l)*s
    let w := Tilt.maskMass (m := m) l
    let b (t : Fin m → Bool) := coreState U ρ (C t)
    let γ (t : Fin m → Bool) (j : Fin (r t)) := coreState U ρ (insert ((e t) j).val (C t))
    a*(∑ t, w t*(∑ j : Fin (r t), (Affinity.collision (γ t j) (b t)/K-1))) ≤
      (m:ℝ)*(η+Real.log ((1-v+v/K)^2+k*(v/K)^2)/2) -
      (∑ t, w t*(completionShift p K (trueSites t) (C t) + (Real.log (Fintype.card d) - (b t).vonNeumann))) +
      2*q + (((p:ℝ)/K-1)*s^2 + a*(6*(p:ℝ)^2/q)/K) * (∑ t, w t*(r t : ℝ)) := by
  classical
  let v := l+(1-l)*s
  let w := Tilt.maskMass (m := m) l
  let X (t : Fin m → Bool) := (MaskAction.conditionalChannel t U).output ρ
  let f (j : Fin m → ZMod p) := Finset.univ.filter (fun i => j i ≠ 0)
  have hmask (t : Fin m → Bool) (j : Fin m → ZMod p) : ((X t).matrix*W j).trace =
      (if ∀ i ∈ f j, t i = true then (ρ.matrix*W j).trace else 0) := by
    simpa only [X, f, Finset.mem_filter,Finset.mem_univ,true_and] using
      MaskAction.conditional_coefficient U W hconj t ρ.matrix j
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hv : 0 ≤ v := add_nonneg hl (mul_nonneg (sub_nonneg.mpr hl1.le) hs)
  have hv' : v < 1 := by
    have hh := mul_pos (sub_pos.mpr hl1) (show 0 < 1-s by linarith)
    dsimp [v]
    nlinarith only [hh]
  have hw (t : Fin m → Bool) : 0 ≤ w t := Finset.prod_nonneg (fun i _ => by cases t i <;> simp [hl,hl1.le])
  have hw1 : ∑ t : Fin m → Bool, w t = 1 := by
    change (∑ t : Fin m → Bool, ∏ i, if t i then l else 1-l) = 1
    rw [←Fintype.prod_sum (fun (_ : Fin m) (v : Bool) => if v then l else 1-l)]
    simp
  let δ (t : Fin m → Bool) := completionShift p K (trueSites t) (C t)
  let E (t : Fin m → Bool) := exteriorMoment U ρ (C t) (e t) (Fintype.card d) K s
  have epos (t : Fin m → Bool) : 0 < E t := exteriorMoment_pos U ρ (C t) (e t)
    (by exact_mod_cast Fintype.card_pos) hK0 hs (by linarith)
  let z : Fin m → Bool := fun _ => false
  have wz : 0 < w z := by simpa [w,Tilt.maskMass,z] using pow_pos (sub_pos.mpr hl1) m
  have hp : 0 < ∑ t, w t*(Real.exp (δ t)*E t) :=
    (mul_pos wz (mul_pos (Real.exp_pos _) (epos z))).trans_le
      (Finset.single_le_sum (fun t _ => mul_nonneg (hw t) (mul_pos (Real.exp_pos _) (epos t)).le) (Finset.mem_univ z))
  have comp := true_tilted_moment U hm ρ C r e hC (Nat.cast_nonneg (Fintype.card d)) hK hl hl1.le hs (by linarith)
  have H := (Real.log_le_log hp comp).trans (radial_tilt_upper W hcard horth ρ X f hmask hv hv' hK0 hk hrad)
  exact integrated_collision_upper U hm ρ hρ C r e w δ hw hw1 q hq (Fintype.card d) K s
    (by exact_mod_cast Fintype.card_pos) hK0 hs hs' hslin H


/-- A Bernoulli mask has expected cardinality m l at each blocklength. -/
theorem mean_trueSites_card (m : ℕ) (l : ℝ) :
    (∑ t : Fin m → Bool, Tilt.maskMass l t*((trueSites t).card:ℝ)) = (m:ℝ)*l := by
  have card (t : Fin m → Bool) : ((trueSites t).card:ℝ) = ∑ i, if t i then (1:ℝ) else 0 := by
    simp [trueSites,Finset.sum_boole]
  have one (i : Fin m) : (∑ t : Fin m → Bool, Tilt.maskMass l t*(if t i then (1:ℝ) else 0)) = l := by
    simpa only [Tilt.maskMass,Finset.mem_singleton,forall_eq,Finset.card_singleton,pow_one] using Tilt.supportSurvival l ({i}:Finset (Fin m))
  simp_rw [card,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [one]
  simp

/-- Near saturation of the true individual mean deficit forces the normalized
mean conditional collision surplus to be small. The entropy shortfall, radial
slack, finite bin-width cost, and true completion cost are explicit. -/
theorem saturation_collision_bound {m p : ℕ} [NeZero p] (hmpos : 0 < m)
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d^2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v)
    (ρ : Entropy.DensityMatrix d) (hρ : ρ.matrix.PosDef)
    (C : (Fin m → Bool) → Finset (Fin m)) (r : (Fin m → Bool) → ℕ)
    (e : ∀ t, Fin (r t) ≃ {i : Fin m // i ∉ C t}) (hC : ∀ t, trueSites t ⊆ C t)
    {q : ℕ} (hq : 0 < q) {K k u l s δ η : ℝ} (hk : 0 ≤ k)
    (hu : 0 < u) (hK : K = 1+k*u) (hl : l=u*K/(1+k*u^2)) (hl0 : 0 ≤ l) (hl1 : l < 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (hslin : 0 ≤ 1-((p:ℝ)/K-2)*s)
    (hrad : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (∑ j, z^(Finset.univ.filter (fun i => j i ≠ 0)).card*Complex.normSq (ρ.matrix*W j).trace) ≤
        Real.exp ((m:ℝ)*(η+Real.log (1+k*z^2)/2)))
    (hsat : (m:ℝ)*(l*Real.log K-Real.log (1+k*u^2)/2-δ) ≤
      ∑ t : Fin m → Bool, Tilt.maskMass l t*(Real.log (Fintype.card d)-(coreState U ρ (trueSites t)).vonNeumann)) :
    let a := s*(1-((p:ℝ)/K-2)*s)
    let A := (1-1/K)^2 + k/K^2
    let w := Tilt.maskMass (m := m) l
    let b (t : Fin m → Bool) := coreState U ρ (C t)
    let γ (t : Fin m → Bool) (j : Fin (r t)) := coreState U ρ (insert ((e t) j).val (C t))
    a*((∑ t, w t*(∑ j : Fin (r t), (Affinity.collision (γ t j) (b t)/K-1)))/(m:ℝ)) ≤
      ((m:ℝ)*(η+δ+A*(1+k*u^2)*((1-l)*s)^2/2) +
        Real.log ((p:ℝ)*K)*(∑ t,w t*(((C t).card-(trueSites t).card:ℕ):ℝ)) + 2*q +
        (((p:ℝ)/K-1)*s^2+a*(6*(p:ℝ)^2/q)/K)*(∑ t,w t*(r t:ℝ)))/(m:ℝ) := by
  classical
  let v := l+(1-l)*s
  let a := s*(1-((p:ℝ)/K-2)*s)
  let A := (1-1/K)^2 + k/K^2
  let w := Tilt.maskMass (m := m) l
  let Δ (t : Fin m → Bool) : ℝ := ((C t).card-(trueSites t).card : ℕ)
  let f (S : Finset (Fin m)) := Real.log (Fintype.card d) - (coreState U ρ S).vonNeumann
  let z := ∑ t, w t*(∑ j : Fin (r t), (Affinity.collision (coreState U ρ (insert ((e t) j).val (C t))) (coreState U ρ (C t))/K-1))
  let H := 1+k*u^2
  let err := (((p:ℝ)/K-1)*s^2+a*(6*(p:ℝ)^2/q)/K)*(∑ t,w t*(r t:ℝ))
  have hK1 : 1 ≤ K := by rw [hK]; linarith only [mul_nonneg hk hu.le]
  have raw := weyl_collision_upper U hm W hcard horth hconj ρ hρ C r e hC hq hK1 hk hl0 hl1 hs hs' hslin hrad
  change a*z ≤ (m:ℝ)*(η+Real.log ((1-v+v/K)^2 + k*(v/K)^2)/2) -
    (∑ t,w t*(completionShift p K (trueSites t) (C t)+f (C t))) + 2*q + err at raw
  have stationary : Real.log ((1-v+v/K)^2+k*(v/K)^2)/2 ≤
      -(Real.log H)/2+A*H*((1-l)*s)^2/2 := by
    have h0 := stationary_tilt k u v hk hu
    change _ ≤ -(Real.log H)/2 + _ at h0
    rw [←hK,←hl] at h0
    simpa only [v,add_sub_cancel_left,A,H] using h0
  have hw (t : Fin m → Bool) : 0 ≤ w t := Finset.prod_nonneg (fun i _ => by cases t i <;> simp [hl0,hl1.le])
  have monotone (t : Fin m → Bool) : f (trueSites t) ≤ f (C t) := by
    have h := (MaskLipschitz.nested U W hcard horth hconj ρ (trueSites t) (C t) (hC t)).1
    change 0 ≤ (coreState U ρ (trueSites t)).vonNeumann - (coreState U ρ (C t)).vonNeumann at h
    dsimp only [f]
    linarith only [h]
  have coreSat : (m:ℝ)*(l*Real.log K-Real.log H/2-δ) ≤ ∑ t,w t*f (C t) :=
    hsat.trans (Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (monotone t) (hw t)))
  have split : (∑ t,w t*(completionShift p K (trueSites t) (C t)+f (C t))) =
      -((m:ℝ)*l)*Real.log K - Real.log ((p:ℝ)*K)*(∑ t,w t*Δ t) + ∑ t,w t*f (C t) := by
    simp only [completionShift,Δ,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,neg_mul,mul_neg,
      Finset.sum_neg_distrib, ←mul_assoc,← Finset.sum_mul]
    rw [show (∑ t,w t*((trueSites t).card:ℝ)) = (m:ℝ)*l from mean_trueSites_card m l]
    ring
  rw [split] at raw
  have hst := mul_le_mul_of_nonneg_left stationary (Nat.cast_nonneg m)
  change a*(z/(m:ℝ)) ≤ ((m:ℝ)*(η+δ+A*H*((1-l)*s)^2/2)+Real.log ((p:ℝ)*K)*(∑ t,w t*Δ t)+2*q+err)/(m:ℝ)
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (show (0:ℝ) ≤ m from (Nat.cast_pos.mpr hmpos).le)
  nlinarith only [raw,hst,coreSat]

private def setMask {m : ℕ} (S : Finset (Fin m)) : Fin m → Bool := fun i => decide (i ∈ S)

private theorem setMask_insert {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    Function.update (setMask S) j true = setMask (insert j S) := by
  funext i
  by_cases h : i=j
  · subst i; simp [setMask]
  · simp [setMask,h]

private theorem setMask_false {m : ℕ} (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    Function.update (setMask S) j false = setMask S := by
  have h : setMask S j = false := by simp [setMask,hj]
  rw [← h,Function.update_eq_self]

/-- A local supermodular second difference transfers the marginal at a fixed
outside coordinate from a set to any larger set that still excludes it. -/
private theorem increment_nested {m : ℕ} (f : (Fin m → Bool) → ℝ)
    (hs : ∀ i j b, i ≠ j → 0 ≤ MaskDerivative.increment (MaskDerivative.increment f i) j b)
    (T C : Finset (Fin m)) (sub : T ⊆ C) (i : Fin m) (hi : i ∉ C) :
    MaskDerivative.increment f i (setMask T) ≤ MaskDerivative.increment f i (setMask C) := by
  induction C using Finset.strongInductionOn
  rename_i C ih
  by_cases eq : T=C
  · rw [eq]
  obtain ⟨j,hj,hsub⟩ := Finset.ssubset_iff_exists_subset_erase.mp
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  have first := ih _ (Finset.erase_ssubset hj) hsub (fun h => hi (Finset.mem_of_mem_erase h))
  have hne : i ≠ j := fun h => hi (h ▸ hj)
  have second := hs i j (setMask (C.erase j)) hne
  change 0 ≤ MaskDerivative.increment f i (Function.update _ j true) -
    MaskDerivative.increment f i (Function.update _ j false) at second
  rw [setMask_insert,Finset.insert_erase hj,setMask_false _ (Finset.notMem_erase _ _)] at second
  exact first.trans (sub_nonneg.mp second)

/-- Physical Umegaki marginal at a retained-set extension by a singleton. -/
def marginalDivergence {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (ρ : Entropy.DensityMatrix d)
    (S : Finset (Fin m)) (i : Fin m) :=
  Affinity.relativeEntropy (coreState U ρ (insert i S)) (coreState U ρ S)

/-- Combining physical supermodularity and the sharp log-p entropy cost shows
that the completed-core sum of marginal divergences loses at most one log p
per newly completed site. -/
theorem completion_divergence {m r p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d^2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v)
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) (T C : Finset (Fin m)) (sub : T ⊆ C)
    (e : Fin r ≃ {i : Fin m // i ∉ C}) :
    (∑ i, if i ∈ T then 0 else marginalDivergence U ρ T i) ≤
      (∑ j : Fin r, marginalDivergence U ρ C ((e j).val)) + ((C.card-T.card:ℕ):ℝ)*Real.log p := by
  classical
  let f (b : Fin m → Bool) := Real.log (Fintype.card d)-((MaskAction.conditionalChannel b U).output ρ).vonNeumann
  have hsup := MaskConvexity.deficit_supermodular U W hcard horth hconj hm ρ
  have eq (S : Finset (Fin m)) (i : Fin m) (hi : i ∉ S) :
      marginalDivergence U ρ S i = MaskDerivative.increment f i (setMask S) := by
    have h := MaskIncrement.adjacent_entropy U W hcard horth hconj hm (setMask S) i ρ
    dsimp only at h
    rw [setMask_insert,setMask_false _ hi] at h
    unfold MaskDerivative.increment
    rw [setMask_insert,setMask_false _ hi]
    change marginalDivergence U ρ S i = (coreState U ρ S).vonNeumann - (coreState U ρ (insert i S)).vonNeumann at h
    change _ = (Real.log _ - (coreState U ρ (insert i S)).vonNeumann) - (Real.log _ - (coreState U ρ S).vonNeumann)
    linarith only [h]
  have per (i : Fin m) : (if i ∈ T then 0 else marginalDivergence U ρ T i) ≤
      (if i ∉ C then marginalDivergence U ρ C i else 0) + (if i ∈ C \ T then Real.log p else 0) := by
    by_cases ht : i ∈ T
    · have hc := sub ht
      simp [ht,hc]
    by_cases hc : i ∈ C
    · have h := MaskLipschitz.adjacent U W hcard horth hconj (setMask T) i ρ
      dsimp only at h
      rw [setMask_insert,setMask_false _ ht] at h
      have he := eq T i ht
      unfold MaskDerivative.increment at he
      rw [setMask_insert,setMask_false _ ht] at he
      change marginalDivergence U ρ T i = (Real.log _ - (coreState U ρ (insert i T)).vonNeumann) -
        (Real.log _ - (coreState U ρ T).vonNeumann) at he
      have h2 : (coreState U ρ T).vonNeumann-(coreState U ρ (insert i T)).vonNeumann ≤ Real.log p := h.2
      have bound : marginalDivergence U ρ T i ≤ Real.log p := by linarith only [he,h2]
      simpa [ht,hc] using bound
    · have hh := increment_nested f hsup T C sub i hc
      rw [←eq T i ht,←eq C i hc] at hh
      simpa [ht,hc] using hh
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
  rw [Finset.sum_add_distrib] at hall
  have sumext : (∑ i : Fin m, if i ∉ C then marginalDivergence U ρ C i else 0) =
      ∑ j : Fin r, marginalDivergence U ρ C ((e j).val) := by
    rw [e.sum_comp (fun k => marginalDivergence U ρ C k.val)]
    symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro i hi
      by_cases h : i ∈ C
      · simp [h]
      · exact False.elim (hi ⟨⟨i,h⟩,rfl⟩)
    · intro i
      simp [i.property]
  rw [sumext] at hall
  simpa only [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset sub] using hall

/-- Near the scalar contact point, moving from the initial independent mask
to its completed core preserves the first-order Umegaki lower bound, apart
from the explicit count of newly completed sites. -/
theorem centered_divergence_lower {m p : ℕ} [NeZero p] (hmpos : 0 < m)
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d^2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v)
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Entropy.DensityMatrix d) (C : (Fin m → Bool) → Finset (Fin m)) (r : (Fin m → Bool) → ℕ)
    (e : ∀ t, Fin (r t) ≃ {i : Fin m // i ∉ C t}) (hC : ∀ t, trueSites t ⊆ C t)
    {k u l z η δ : ℝ} (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1)
    (hl : l=u*(1+k*u)/(1+k*u^2)) (hz : 0 < z) (hzl : z < l) (hl1 : l < 1)
    (hrad : (∑ j, u^(Finset.univ.filter (fun i => j i ≠ 0)).card*Complex.normSq (ρ.matrix*W j).trace) ≤
      Real.exp ((m:ℝ)*(Real.log (1+k*u^2)/2+η)))
    (hsat : (m:ℝ)*(l*Real.log (1+k*u)-Real.log (1+k*u^2)/2-δ) ≤
      ∑ t : Fin m → Bool, Tilt.maskMass l t*(Real.log (Fintype.card d)-(coreState U ρ (trueSites t)).vonNeumann)) :
    let θ := Real.log (1+k*u)
    let w := Tilt.maskMass (m := m) l;
    -(1-l)*((δ+η)/z + z/(l*(1-l))) -
      (Real.log p-θ)*(∑ t,w t*(((C t).card-(trueSites t).card:ℕ):ℝ))/(m:ℝ) ≤
      (∑ t, w t*(∑ j : Fin (r t), (marginalDivergence U ρ (C t) ((e t) j).val-θ)))/(m:ℝ) := by
  classical
  let w := Tilt.maskMass (m := m) l
  let θ := Real.log (1+k*u)
  let err := (δ+η)/z + z/(l*(1-l))
  let Δ (t : Fin m → Bool) : ℝ := ((C t).card-(trueSites t).card : ℕ)
  let a (t : Fin m → Bool) := ∑ i, if i ∈ trueSites t then 0 else marginalDivergence U ρ (trueSites t) i
  let c (t : Fin m → Bool) := ∑ j : Fin (r t), marginalDivergence U ρ (C t) ((e t) j).val
  have hl0 := (hz.trans hzl).le
  have hw (t : Fin m → Bool) : 0 ≤ w t := Finset.prod_nonneg (fun i _ => by cases t i <;> simp [hl0,hl1.le])
  have hw1 : ∑ t : Fin m → Bool, w t = 1 := by
    change (∑ t : Fin m → Bool, ∏ i, if t i then l else 1-l) = 1
    rw [←Fintype.prod_sum (fun (_ : Fin m) (v : Bool) => if v then l else 1-l)]
    simp
  have truth (t : Fin m → Bool) : setMask (trueSites t) = t := by
    funext i
    cases h : t i <;> simp [setMask,trueSites,h]
  have state (t : Fin m → Bool) : coreState U ρ (trueSites t) = (MaskAction.conditionalChannel t U).output ρ := by
    change (MaskAction.conditionalChannel (setMask (trueSites t)) U).output ρ = _
    rw [truth]
  have contact := Contact.bellContact k u hk hu hu'
  dsimp only at contact
  rw [←hl] at contact
  have hrate : Contact.binaryKL l u + Real.log (1+k*u^2)/2 = l*Real.log (1+k*u)-Real.log (1+k*u^2)/2 := by linarith
  have near : (m:ℝ)*(Contact.binaryKL l u + Real.log (1+k*u^2)/2-δ) ≤
      MaskDerivative.mean (fun t => Real.log (Fintype.card d)-((MaskAction.conditionalChannel t U).output ρ).vonNeumann) l := by
    rw [hrate]
    simpa only [state] using hsat
  have raw := ContactIncrement.missing_divergence U W hcard horth hconj hm ρ k u l z η δ hk hu hu' hl hz hzl hl1 hrad near
  have unm (t : Fin m → Bool) (i : Fin m) :
      (MaskAction.conditionalChannel (Function.update t i true) U).output ρ =
      coreState U ρ (insert i (trueSites t)) := by
    change _ = (MaskAction.conditionalChannel (setMask (insert i (trueSites t))) U).output ρ
    rw [←setMask_insert,truth]
  have localEq (t : Fin m → Bool) : (∑ i, if t i then 0 else Affinity.relativeEntropy
      ((MaskAction.conditionalChannel (Function.update t i true) U).output ρ) ((MaskAction.conditionalChannel t U).output ρ)) = a t := by
    rw [←state t]
    dsimp only [a,marginalDivergence]
    apply Finset.sum_congr rfl
    intro i _
    rw [unm]
    cases h : t i <;> simp [trueSites,h]
  change (1-l)*(m:ℝ)*(θ-err) ≤ ∑ t, w t * _ at raw
  simp_rw [localEq] at raw
  have per (t : Fin m → Bool) : a t ≤ c t + Δ t*Real.log p :=
    completion_divergence U W hcard horth hconj hm ρ _ _ (hC t) (e t)
  have lo := raw.trans (Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (per t) (hw t)))
  simp only [mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul] at lo
  have size (t : Fin m → Bool) : (r t : ℝ) = (m:ℝ)-((trueSites t).card:ℝ)-Δ t := by
    have h := Fintype.card_congr (e t)
    simp only [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_coe] at h
    have hsub := Finset.card_le_card (hC t)
    have hc : (C t).card ≤ m := by simpa using (Finset.card_le_univ (C t))
    dsimp only [Δ]
    rw [Nat.cast_sub hsub]
    have hn : (r t:ℝ) + ((C t).card:ℝ) = m := by exact_mod_cast (show r t + (C t).card = m by omega)
    linarith only [hn]
  have res : (∑ t,w t*(r t:ℝ)) = (m:ℝ)*(1-l) - ∑ t,w t*Δ t := by
    simp_rw [size,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hw1,one_mul]
    rw [show (∑ t,w t*((trueSites t).card:ℝ)) = (m:ℝ)*l from mean_trueSites_card m l]
    ring
  have center : (∑ t, w t*(∑ j : Fin (r t), (marginalDivergence U ρ (C t) ((e t) j).val-θ))) =
      (∑ t,w t*c t) - (∑ t,w t*(r t:ℝ))*θ := by
    simp only [c,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_sub,←mul_assoc,← Finset.sum_mul]
  change -(1-l)*err - (Real.log p-θ)*(∑ t,w t*Δ t)/(m:ℝ) ≤ _/(m:ℝ)
  rw [center,res]
  have hm' : (0:ℝ) < m := by exact_mod_cast hmpos
  apply (le_div_iff₀ hm').2
  rw [sub_mul,div_mul_cancel₀ _ hm'.ne']
  nlinarith only [lo]

/-- Finite near-saturation bound for the physical collision minus Umegaki entropy defect,
using the same input, all masks, and the same finite family of unitaries. -/
theorem conditional_defect_bound {m p : ℕ} [NeZero p] (hmpos : 0 < m)
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hm : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * (U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d^2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v)
    (ρ : Entropy.DensityMatrix d) (hρ : ρ.matrix.PosDef)
    (C : (Fin m → Bool) → Finset (Fin m)) (r : (Fin m → Bool) → ℕ)
    (e : ∀ t, Fin (r t) ≃ {i : Fin m // i ∉ C t}) (hC : ∀ t, trueSites t ⊆ C t)
    {q : ℕ} (hq : 0 < q) {K k u l s z δ η : ℝ} (hk : 0 ≤ k)
    (hu : 0 < u) (hu1 : u < 1) (hK : K = 1+k*u) (hl : l=u*K/(1+k*u^2)) (hl0 : 0 ≤ l) (hl1 : l < 1)
    (hz : 0 < z) (hzl : z < l) (hs : 0 < s) (hs' : s ≤ 1/2) (hslin : 0 < 1-((p:ℝ)/K-2)*s)
    (hrad : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (∑ j, z^(Finset.univ.filter (fun i => j i ≠ 0)).card*Complex.normSq (ρ.matrix*W j).trace) ≤
        Real.exp ((m:ℝ)*(η+Real.log (1+k*z^2)/2)))
    (hsat : (m:ℝ)*(l*Real.log K-Real.log (1+k*u^2)/2-δ) ≤
      ∑ t : Fin m → Bool, Tilt.maskMass l t*(Real.log (Fintype.card d)-(coreState U ρ (trueSites t)).vonNeumann)) :
    let a := s*(1-((p:ℝ)/K-2)*s)
    let A := (1-1/K)^2 + k/K^2
    let θ := Real.log K
    let w := Tilt.maskMass (m := m) l
    let b (t : Fin m → Bool) := coreState U ρ (C t)
    let γ (t : Fin m → Bool) (j : Fin (r t)) := coreState U ρ (insert ((e t) j).val (C t))
    let Δ := ∑ t,w t*(((C t).card-(trueSites t).card:ℕ):ℝ)
    let R := ∑ t,w t*(r t:ℝ)
    let B := (m:ℝ)*(η+δ+A*(1+k*u^2)*((1-l)*s)^2/2) +
      Real.log ((p:ℝ)*K)*Δ+2*q+(((p:ℝ)/K-1)*s^2+a*(6*(p:ℝ)^2/q)/K)*R
    (∑ t,w t*(∑ j : Fin (r t), (Affinity.collision (γ t j) (b t)/K - 1 -
      (Affinity.relativeEntropy (γ t j) (b t)-θ))))/(m:ℝ) ≤
      (B/(m:ℝ))/a + (1-l)*((δ+η)/z+z/(l*(1-l))) + (Real.log p-θ)*Δ/(m:ℝ) := by
  classical
  let a := s*(1-((p:ℝ)/K-2)*s)
  let A := (1-1/K)^2 + k/K^2
  let θ := Real.log K
  let w := Tilt.maskMass (m := m) l
  let b (t : Fin m → Bool) := coreState U ρ (C t)
  let γ (t : Fin m → Bool) (j : Fin (r t)) := coreState U ρ (insert ((e t) j).val (C t))
  let Δ := ∑ t,w t*(((C t).card-(trueSites t).card:ℕ):ℝ)
  let R := ∑ t,w t*(r t:ℝ)
  let B := (m:ℝ)*(η+δ+A*(1+k*u^2)*((1-l)*s)^2/2) +
    Real.log ((p:ℝ)*K)*Δ+2*q+(((p:ℝ)/K-1)*s^2+a*(6*(p:ℝ)^2/q)/K)*R
  let G := ∑ t,w t*(∑ j : Fin (r t), (Affinity.collision (γ t j) (b t)/K-1))
  let J := ∑ t,w t*(∑ j : Fin (r t), (Affinity.relativeEntropy (γ t j) (b t)-θ))
  let E := (1-l)*((δ+η)/z+z/(l*(1-l)))
  let F := (Real.log p-θ)*Δ/(m:ℝ)
  have upper := saturation_collision_bound hmpos U hm W hcard horth hconj ρ hρ C r e hC
    hq hk hu hK hl hl0 hl1 hs.le hs' hslin.le hrad hsat
  change a*(G/(m:ℝ)) ≤ B/(m:ℝ) at upper
  have hrad0 := hrad u hu.le hu1.le
  rw [add_comm η] at hrad0
  have hsat0 := hsat
  rw [hK] at hsat0
  have lower := centered_divergence_lower hmpos U W hcard horth hconj hm ρ C r e hC hk hu hu1
    (by rwa [←hK]) hz hzl hl1 hrad0 hsat0
  rw [←hK] at lower
  change -(1-l)*((δ+η)/z+z/(l*(1-l))) - F ≤ J/(m:ℝ) at lower
  have low : -E-F ≤ J/(m:ℝ) := by dsimp only [E]; linarith only [lower]
  have gu : G/(m:ℝ) ≤ (B/(m:ℝ))/a :=
    (le_div_iff₀ (mul_pos hs hslin)).2 ((mul_comm _ _).le.trans upper)
  have combine := sub_le_sub gu low
  have dif :
      (∑ t,w t*(∑ j : Fin (r t), (Affinity.collision (γ t j) (b t)/K - 1 -
        (Affinity.relativeEntropy (γ t j) (b t)-θ)))) = G-J := by
    simp only [G,J,Finset.sum_sub_distrib,mul_sub]
  change _/(m:ℝ) ≤ (B/(m:ℝ))/a+E+F
  rw [dif,sub_div]
  linarith only [combine]

end Nonadditivity.Collision
