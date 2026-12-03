import CapacityGap.SMPhysicalRowsRecord
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Entropy and relative-entropy bounds for the SM's physical states in bits. -/
noncomputable section

namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder

/-- The support-inclusive Petz affinity estimate with a base-two exponential. -/
theorem jensen_affinity_bits {d : Type*} [Fintype d] [DecidableEq d] (a b : DensityMatrix d)
    (hsupp : ∀ i j, 0 < a.weights i → b.weights j = 0 → mix (basis a) (basis b) i j = 0) :
    (2 : ℝ) ^ (-(relativeEntropy a b / Real.log 2) / 2) ≤ (root a * root b).trace.re := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  convert jensen_affinity a b hsupp using 2
  field_simp

end Nonadditivity.Affinity

namespace Nonadditivity.SMPhysicalRows
open QIT Entropy Channels LocalChart PhysicalSprinkling SprinkledGeometry SprinkledMask
open SprinkledRecovery BlockSchur FourierRecord Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool
local notation "Mat" => CMatrix (Fin n → A.R)

/-- One witness gives the entropy, Holevo information, and Born errors for the same
Fourier coefficient distribution at the given masks. No recovery inequality is assumed. -/
theorem fourier_record_bits (ρ : DensityMatrix (Fin n → A.R)) (b c : Mask)
    (P : Fin (n*m) → Mat) (k : ℝ) (hk : 0 < k)
    (tests : ∀ i, coreMask A b i=false → 0≤P i ∧ P i≤1 ∧
      (MaskAction.conditionalChannel (Function.update (coreMask A b) i true) (A.system n).U).map (P i)=P i ∧
      (MaskAction.conditionalChannel (coreMask A b) (A.system n).U).map (P i)≤k • 1) :
    let f := fun mask => deficit (A.system n) ρ mask / Real.log 2
    let base := coreMask A b
    let mask := joinMask base c
    let z := state (A.system n) ρ mask
    ∃ R : Record A b c,
      f mask - f base ≤ shannon R.prob / Real.log 2 ∧
      R.information / Real.log 2 ≤ (sites base).card * Real.logb 2 p - 2*f base ∧
      (∀ j i y, 0 ≤ R.effect j i y ∧ R.effect j i y ≤ 1) ∧
      (∀ j i, ∑ y, R.effect j i y ≤ ((p:ℝ)*k) • 1) ∧
      (∀ j i, R.error j i = SprinkledTrials.rejection A z (P (rowIndex A b c j i)) k) ∧
      ∀ i, mask i=false →
        ((state (A.system n) ρ (Function.update mask i true)).matrix * P i).trace =
        ((state (A.system n) ρ (Function.update base i true)).matrix * P i).trace := by
  intro f base mask z
  obtain ⟨R, gain, memory, effects⟩ := fourier_record A ρ b c P k hk tests
  have pos := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  refine ⟨R, ?_, ?_, effects⟩
  · simpa only [f, ← sub_div] using div_le_div_of_nonneg_right gain pos
  · convert div_le_div_of_nonneg_right memory pos using 1
    dsimp only [f, Real.logb]
    ring

end Nonadditivity.SMPhysicalRows
