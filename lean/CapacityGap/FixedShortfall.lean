import CapacityGap.ShortfallClaim
import CapacityGap.ShortfallLimit
import CapacityGap.TrialRecovery
import CapacityGap.ChartPresentation

/-! Uniform entropy shortfall for a single finite displacement family.
The margin and the family are selected before any number of tensor copies. -/
noncomputable section
open Filter Topology
open scoped Classical Matrix MatrixOrder ComplexOrder
namespace Nonadditivity.FixedShortfall
open LocalChart QualitativeParameters ShortfallLimit

theorem physical {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 10^8≤Q.L) : TrialRoom Q := by
  intro g hg A T δ ω P X K near hw eff
  exact TrialRecovery.bound A Q big hg T δ ω hw P (by simpa only [Q.k_eq] using eff) near

theorem charts (p : ℕ) [Fact p.Prime] (big : 10^8≤Real.log (p:ℝ)) (Q : Bounds p) :
    ∃ (A : ∀ j : ℕ,Chart p (j+1)) (ε : ℝ), 0<ε ∧
      ∀ᶠ j : ℕ in atTop, (A j).shortfall Q.l (Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2) ε := by
  let A := fun j : ℕ => Classical.choice (select p (j+1) (Nat.succ_pos _) (by linarith only [big]))
  have L : 10^8≤Q.L := Q.L_eq ▸ big
  obtain ⟨ε,he,tail⟩ := uniform Q L (physical Q L) A
  exact ⟨A,ε,he,tail⟩

end Nonadditivity.FixedShortfall
open Nonadditivity
open Nonadditivity.Entropy Nonadditivity.Channels

/-- Use the proposition elaborated in the channel model's original import context. -/
elab "physicalShortfallStatement%" : term => do
  return (← Lean.getConstInfo ``Nonadditivity.FixedShortfall.statement).type.bindingDomain!

theorem Nonadditivity.fixedMaskEntropyShortfall : physicalShortfallStatement% := by
  obtain ⟨p,hp,big⟩ := QualitativeParameters.exists_prime
  letI : Fact p.Prime := ⟨hp⟩
  let Q := Classical.choice (QualitativeParameters.bounds p big)
  obtain ⟨A,ε,he,tail⟩ := FixedShortfall.charts p big Q
  obtain ⟨j,hj⟩ := tail.exists
  apply ChartPresentation.frozen_witness (A j) (Nat.succ_pos _) (by linarith only [big]) ε he
  dsimp only
  simpa only [Q.l_eq,Q.theta_eq,Q.u_eq,Q.root_eq,Q.k_eq] using hj
