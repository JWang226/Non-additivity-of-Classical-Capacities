import CapacityGap.DeterministicChannelsForm
import CapacityGap.DeterministicChannelsPassing

/-! The physical direct sum satisfies the finite entropy trial's moment premise.
The same argument applies when local forms are repeated in any order. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open CoreTensor BlockCoordinates Finset RandomForm DeterministicFrequency
open scoped Classical Matrix Kronecker Matrix.Norms.L2Operator
variable {p m n : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem product_moment_radius (J : Fin n → UpperPairs (Fin m) → ZMod p)
    (X : ∀ j, Representation (ChartCore.matrix (J j)).toBilin' d)
    (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) (hm : 0 < m)
    (pass : ∀ j, Passes q.u q.l (J j)) (ρ : Entropy.DensityMatrix (Fin n → d)) :
    let Y := manyRepresentation (fun j => (ChartCore.matrix (J j)).toBilin') X
    (∑ v, q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*((m:ℝ)^(-(1/8:ℝ)) + Real.log (1+q.k*q.u^2)/2)) := by
  intro Y
  let w (v : Fin m → ZMod p) := q.u^(univ.filter (fun i => v i ≠ 0)).card
  let C := threshold p m q.u
  let B j := ∑ v, (w v : ℂ) • ((X j).W v ⊗ₖ ((X j).W v)ᴴ)
  have herm (j : Fin n) : (B j).IsHermitian := Moment.doubled_isHermitian w (X j).W
    (fun v => by simp [w]) (X j).adjoint
  have bound (j : Fin n) : ‖B j‖ ≤ C := by
    simpa only [B,w,Complex.ofReal_pow] using passing_doubled_norm (J j) (X j) two (pass j)
  have tensor := DeterministicEntropy.heterogeneous_good_moment (fun _ => w) (fun j => (X j).W)
    herm bound ρ
  let f (vs : Fin n → Fin m → ZMod p) :=
    (∏ j, w (vs j)) * Complex.normSq (ρ.matrix * Moment.blockTensor (fun j => (X j).W (vs j))).trace
  have sumEq : (∑ v, q.u^(univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix*Y.W v).trace) =
      ∑ vs, f vs := by
    simp_rw [LocalChart.radial_weight (n:=n) (m:=m) q.u]
    exact (blocks (p:=p) n m).toEquiv.sum_comp f
  rw [sumEq]
  apply tensor.trans_eq
  rw [Fintype.card_fin,show C = _ from threshold_exp hm q.u,← Real.exp_nat_mul,q.k_eq,Nat.cast_mul]
  congr 1
  ring

end Nonadditivity.DeterministicCatalogue
