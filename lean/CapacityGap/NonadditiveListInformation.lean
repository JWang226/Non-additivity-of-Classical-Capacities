import CapacityGap.NonadditiveListRecovery

/-! Quantum information extracted from finite row tests obeying manuscript list recovery. -/

noncomputable section
namespace Nonadditivity.NonadditiveList

open Finset Entropy Channels
open scoped Matrix MatrixOrder ComplexOrder

/-- A quantum register that passes row tests for a linear image must retain
information about the source word. This entropy-tree estimate applies for an
arbitrary word cutoff, word law and quantum memory. -/
theorem query_information {p b q B : ℕ} [Fact p.Prime] (hq : 0 < q) (hB : 0 < B)
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (f : Fin q → (Fin b → ZMod p) →ₗ[ZMod p] ZMod p)
    (lists : Recovers (fun i x => f i x) p B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i y, 0 ≤ E i y) (unit : ∀ i y, E i y ≤ 1)
    (k : ℝ) (hk : 1 ≤ k) (small : Real.log k ≤ Real.log p / 2)
    (pack : ∀ i, ∑ y, E i y ≤ k • (1 : Matrix d d ℂ)) :
    let ε := ∑ x, w x * (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))
    shannon w / 3 - (Real.log 2 / 3) * (200 * B) -
        b * (Real.log 2 + (3 * Real.log p / q) * ε) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  have prime := (Fact.out : p.Prime)
  have hL := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast prime.one_lt)
  have held := TreeRecovery.ensemble_information hq w hw hs ρ f E pos unit
    (Real.log p) (B : ℝ) k 0 (by simp) hL (by exact_mod_cast hB) hk le_rfl small
    (by simpa using pack) (tree_condition prime.one_le lists)
  dsimp only at held ⊢
  simp only [Module.finrank_fin_fun, zero_add] at held
  linarith only [held]

end Nonadditivity.NonadditiveList
