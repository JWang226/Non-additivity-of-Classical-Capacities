import CapacityGap.CatalogueSharpForm
import CapacityGap.DeterministicChannelsForm
import CapacityGap.DeterministicEntropyMoment
import CapacityGap.QualitativeParameters
import CapacityGap.LocalChart

/-! The same strengthened norm controls both physical channels. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency CoreTensor BlockCoordinates
open scoped Classical Matrix Kronecker Matrix.Norms.L2Operator

variable {p b n : ℕ} [Fact p.Prime]

theorem sharp_threshold_exp (hb : 0 < b) (α : ℝ) :
    sharpNormThreshold p b α =
      Real.exp ((b:ℝ)*(Real.log (1+((p:ℝ)-1)*α^2)/2 + 4*Real.log p/Real.sqrt b)) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have base : 0 < 1+((p:ℝ)-1)*α^2 := by positivity
  have bp : (0:ℝ)<b := Nat.cast_pos.mpr hb
  have rp := Real.sqrt_pos.mpr bp
  have expo : (b:ℝ)*(4*Real.log p/Real.sqrt b) = Real.log p*(4*Real.sqrt b) := by
    rw [←mul_div_assoc,div_eq_iff rp.ne']
    calc
      _ = 4*Real.log p*(b:ℝ) := by ring
      _ = 4*Real.log p*(Real.sqrt b)^2 := by rw [Real.sq_sqrt bp.le]
      _ = _ := by ring
  rw [sharpNormThreshold,Real.rpow_def_of_pos (lt_trans zero_lt_one hp),mul_add,expo,Real.exp_add,
    Real.exp_nat_mul,Real.exp_half,Real.exp_log base,mul_comm]

theorem sharp_doubled_norm {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (J : Forms p b) (X : Representation (ChartCore.matrix J).toBilin' d) (two : (2:ZMod p) ≠ 0)
    {α : ℝ} (ok : ‖RandomMoment.radialOperator J α‖ ≤ sharpNormThreshold p b α) :
    ‖∑ v, ((α:ℂ)^(univ.filter (fun i => v i ≠ 0)).card) • ((X.W v) ⊗ₖ (X.W v)ᴴ)‖ ≤
      sharpNormThreshold p b α := by
  rw [RandomMoment.doubled_norm_eq_regular J X.W two X.zero _ X.adjoint X.trace]
  · exact ok
  · intro v w; simpa only [PhysicalWeyl.alternating_eq] using X.mul v w

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem sharp_product_moment (J : Fin n → UpperPairs (Fin b) → ZMod p)
    (X : ∀ j, Representation (ChartCore.matrix (J j)).toBilin' d)
    (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) (hm : 0 < b)
    (pass : ∀ j, ‖RandomMoment.radialOperator (J j) q.u‖ ≤ sharpNormThreshold p b q.u) (ρ : Entropy.DensityMatrix (Fin n → d)) :
    let Y := manyRepresentation (fun j => (ChartCore.matrix (J j)).toBilin') X
    (∑ v, q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*Y.W v).trace) ≤
      Real.exp (((n*b:ℕ):ℝ)*(4*Real.log p/Real.sqrt b + Real.log (1+q.k*q.u^2)/2)) := by
  intro Y
  let w (v : Fin b → ZMod p) := q.u^(univ.filter (fun i => v i ≠ 0)).card
  let C := sharpNormThreshold p b q.u
  let B j := ∑ v, (w v : ℂ) • ((X j).W v ⊗ₖ ((X j).W v)ᴴ)
  have herm (j : Fin n) : (B j).IsHermitian := Moment.doubled_isHermitian w (X j).W
    (fun v => by simp [w]) (X j).adjoint
  have bound (j : Fin n) : ‖B j‖ ≤ C := by
    simpa only [B,w,Complex.ofReal_pow] using sharp_doubled_norm (J j) (X j) two (pass j)
  have tensor := DeterministicEntropy.heterogeneous_good_moment (fun _ => w) (fun j => (X j).W)
    herm bound ρ
  let f (vs : Fin n → Fin b → ZMod p) :=
    (∏ j, w (vs j)) * Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => (X j).W (vs j))).trace
  have sumEq : (∑ v, q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*Y.W v).trace) =
      ∑ vs, f vs := by
    simp_rw [LocalChart.radial_weight (n:=n) (m:=b) q.u]
    exact (blocks (p:=p) n b).toEquiv.sum_comp f
  rw [sumEq]
  apply tensor.trans_eq
  rw [Fintype.card_fin,show C = _ from sharp_threshold_exp hm q.u,← Real.exp_nat_mul,q.k_eq,Nat.cast_mul]
  congr 1
  ring

end Nonadditivity.DeterministicCatalogue
