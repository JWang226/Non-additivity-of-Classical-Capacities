import CapacityGap.RecoveryFrame
import CapacityGap.NonadditiveMeanCore

/-! Physical inputs for the uniform contradiction on admissible forms. -/
noncomputable section
namespace Nonadditivity.LocalChart.RecoveryFrame
open Channels Entropy
open scoped Matrix MatrixOrder ComplexOrder

variable {p m : ℕ} [Fact p.Prime] (F : RecoveryFrame p m)

def meanDeficit (n : ℕ) (ρ : DensityMatrix (Fin (n+1) → F.R)) (l : ℝ) : ℝ :=
  ∑ b, Tilt.maskMass l b * (Real.log (Fintype.card (Fin (n+1) → F.R)) -
    ((MaskAction.conditionalChannel b (F.system (n+1)).U).output ρ).vonNeumann)

def shortfall (l ceiling τ : ℝ) : Prop :=
  ∀ n ρ, F.meanDeficit n ρ l ≤ (((n+1)*m : ℕ) : ℝ)*(ceiling-τ)

structure Trial where
  copies : ℕ
  state : DensityMatrix (Fin (copies+1) → F.R)
  full_rank : state.matrix.PosDef

variable {F}

def Trial.block (T : F.Trial) (hm : 0 < m) : LocalTests.Block p :=
  LocalChart.input (F.system (T.copies+1)) (Nat.mul_pos (Nat.succ_pos _) hm)
    T.state T.full_rank (LocalChart.complete F.C) (LocalChart.contains F.contains)

theorem Trial.saturated_of_near (T : F.Trial) (hm : 0 < m) (k u l K δ : ℝ)
    (near : (((T.copies+1)*m : ℕ) : ℝ)*(l*Real.log K-Real.log (1+k*u^2)/2-δ) ≤
      F.meanDeficit T.copies T.state l) : (T.block hm).saturated k u l K δ := by
  let n := T.copies+1
  change _ ≤ ∑ b, Tilt.maskMass l b * (Real.log (Fintype.card (Fin n → F.R)) -
    (Collision.coreState (F.system n).U T.state (Collision.trueSites b)).vonNeumann)
  have mask (b : Fin (n*m) → Bool) : (fun i => decide (i ∈ Collision.trueSites b))=b := by
    funext j
    simp [Collision.trueSites]
  simpa only [Collision.coreState, mask] using near

theorem witness (F : RecoveryFrame p m) (l ceiling τ : ℝ) (bad : ¬F.shortfall l ceiling τ) :
    ∃ T : F.Trial, (((T.copies+1)*m : ℕ) : ℝ)*(ceiling-τ) < F.meanDeficit T.copies T.state l := by
  by_contra! all
  apply bad
  intro n ρ
  apply Collision.entropy_bound_of_full_rank
    (fun b => MaskAction.conditionalChannel b (F.system (n+1)).U)
    (Tilt.maskMass l) (Real.log (Fintype.card (Fin (n+1) → F.R))) _
  exact fun σ hσ => all ⟨n, σ, hσ⟩

end Nonadditivity.LocalChart.RecoveryFrame
