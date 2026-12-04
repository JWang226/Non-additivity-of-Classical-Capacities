import CapacityGap.DeterministicEntropyTrial
import CapacityGap.DeterministicEffects

/-! Finite joint records whose tests are constructed from near saturation.
There is no assumed recovery measurement in this statement. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative Finset SMPhysicalRows SprinkledTrials
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)

/-- Each block can have its own Weyl form and completion. The assembled
record and all row tests follow from the single-weight estimate and
near saturation, with positive definiteness needed only for this intermediate
construction. The resulting normalized entropy bounds and errors are uniform
in the number of blocks. -/
theorem packed_record (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L)
    (hm : 0<m) (hn : 0<n) (large : p^128 ≤ m)
    (ρ : Entropy.DensityMatrix d) (full : ρ.matrix.PosDef) (δ η : ℝ)
    (slack : η+δ ≤ 2*((p:ℝ)^12)⁻¹)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2)))
    (near : (((n*m:ℕ):ℝ))*(Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2-δ)≤
      mean (deficit (system A h₂ Y hd) ρ) Q.l) :
    let t := 15/Q.L
    let r := 1/Real.sqrt m
    ∃ R : Assignment A, R.Packed Q.root ∧ ∀ z, 0<z → z<Q.l →
      wordBound Q.l t Q.theta Q.L δ η r z ≤ R.wordRate Q.l t ∧
      R.infoRate Q.l t ≤ ShortfallBudget.memoryBound Q.l Q.theta Q.L (Real.log (1+Q.k*Q.u^2)) δ r ∧
      R.errorRate Q.l t ≤ rejectionBound Q.theta (centerBound Q.l t Q.theta Q.L δ η r z) (2*(DeterministicContact.spectralScale p ^ 24)⁻¹) := by
  intro t r
  let S := system A h₂ Y hd
  let C := completion A
  let X := LocalChart.input S (Nat.mul_pos hn hm) ρ full C (contains A)
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have large' : (p:ℝ)^128 ≤ m := by exact_mod_cast large
  have npos : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have mpos : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have hroot : (p:ℝ)^64 ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    simpa only [← pow_mul] using large'
  have hcomp : X.completionRate Q.l ≤ ((p:ℝ)^64)⁻¹ := by
    have med : mean (NonadditiveMeanCore.added C) Q.l ≤ (n:ℝ)*Real.sqrt m := by
      rw [show C=completion A from rfl, completion_mean]
      simpa using sum_le_sum (s:=univ) (fun j _ => size j)
    change mean (NonadditiveMeanCore.added C) Q.l / ((n*m:ℕ):ℝ) ≤ _
    calc
      _ ≤ ((n:ℝ)*Real.sqrt m)/((n*m:ℕ):ℝ) := div_le_div_of_nonneg_right med (Nat.cast_nonneg _)
      _ = (Real.sqrt m)⁻¹ := by
        push_cast
        field_simp [npos.ne',mpos.ne',(Real.sqrt_pos.mpr mpos).ne']
        nlinarith only [Real.sq_sqrt mpos.le]
      _ ≤ _ := inv_anti₀ (by positivity) hroot
  have dim : (X.m:ℝ)⁻¹ ≤ ((p:ℝ)^128)⁻¹ := by
    apply inv_anti₀ (by positivity)
    change (p:ℝ)^128 ≤ ((n*m:ℕ):ℝ)
    exact_mod_cast large.trans (Nat.le_mul_of_pos_left _ hn)
  have sat : X.saturated Q.k Q.u Q.l (1+Q.k*Q.u) δ := by
    change _ ≤ ∑ b, Tilt.maskMass Q.l b * (Real.log (Fintype.card d) -
      (Collision.coreState S.U ρ (Collision.trueSites b)).vonNeumann)
    have mask (b : Fin (n*m) → Bool) : (fun i => decide (i ∈ Collision.trueSites b))=b := by
      funext j
      simp [Collision.trueSites]
    have θeq : Q.theta=Real.log (1+Q.k*Q.u) := Q.theta_eq.trans (congrArg Real.log Q.ratio.symm)
    simpa only [Collision.coreState, mask, ←θeq] using near
  obtain ⟨E,hE,baseline⟩ := DeterministicContact.packed_effects Q big X (η:=η) (δ:=δ) rad sat slack hcomp dim
  let P : (Fin (n*m) → Bool) → Fin (n*m) → Matrix d d ℂ := extend X E
  have bind (b) : bits (X.C b) = coreMask A b := completion_bits A b
  have tests (b i) (hi : coreMask A b i=false) := extended_tests X E _ hE b i (by simpa only [bind] using hi)
  have tests' (b i) (hi : coreMask A b i=false) : 0≤P b i ∧ P b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update (coreMask A b) i true) (noise A Y)).map (P b i)=P b i ∧
      (MaskAction.conditionalChannel (coreMask A b) (noise A Y)).map (P b i)≤ (1+Q.k*Q.u)⁻¹ • 1 := by
    simpa only [bind] using tests b i hi
  obtain ⟨R,pack,bounds⟩ := trial_record A h₂ Y hd Q big hm hn ρ δ η P size rad tests' near
  refine ⟨R,pack,?_⟩
  intro z hz hz'
  obtain ⟨word,mem,err⟩ := bounds z hz hz'
  refine ⟨word,mem,err.trans ?_⟩
  have bound (b i) : old X E b i = 1-((output A Y ρ (Function.update (coreMask A b) i true)).matrix*P b i).trace.re := by
    simpa only [bind] using old_physical X E b i
  simp_rw [←bound]
  have id := oldMean X E Q.l t
  change (1-t)*mean (fun b => ∑ i,if i∈C b then 0 else old X E b i) Q.l/((n*m:ℕ):ℝ) = _ at id
  rw [id]
  have ht : 0 ≤ t := div_nonneg (by norm_num) (by linarith only [big])
  have ht' : t ≤ 1 := (div_le_one (by linarith only [big] : 0<Q.L)).mpr (by linarith only [big])
  unfold rejectionBound
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by positivity)
  exact (mul_le_mul_of_nonneg_left baseline (sub_nonneg.mpr ht')).trans
    (mul_le_of_le_one_left (by positivity) (by linarith only [ht]))

end Nonadditivity.DeterministicEntropy.Physical
