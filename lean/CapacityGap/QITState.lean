import Nonadditivity.Entropy
import QIT.Information.Entropy.Entropy

/-! Entropy conversion between QIT states (bits) and the channel model (nats). -/
noncomputable section
namespace Nonadditivity.FlagEntropy
open Entropy

theorem shannon_bits_to_nats {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    (-(∑ i, QIT.xlog2 (p i))) * Real.log 2 = shannon p := by
  rw [neg_mul, Finset.sum_mul, shannon]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i = 0 <;>
    simp [QIT.xlog2, QIT.log2, h, (Real.log_pos one_lt_two).ne', mul_assoc, div_eq_mul_inv]

variable {d : Type*} [Fintype d] [DecidableEq d]

def toState (ρ : DensityMatrix d) : QIT.State d := ⟨ρ.matrix, ρ.positive, ρ.normalized⟩

theorem toState_entropy (ρ : DensityMatrix d) :
    (toState ρ).vonNeumann * Real.log 2 = ρ.vonNeumann :=
  shannon_bits_to_nats ρ.weights

end Nonadditivity.FlagEntropy
