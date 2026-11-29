import CapacityGap.CapacityClaim
import CapacityGap.FixedShortfall
import CapacityGap.ActualPair
import CapacityGap.SubsetPowers
import CapacityGap.PhysicalBell

/-! One finite pair witnessing both strict capacity inequalities. -/
noncomputable section
open Filter Topology
open scoped Classical Matrix
namespace Nonadditivity
open ActualConsequences LocalChart ChartPresentation QualitativeParameters

/-- Use the proposition elaborated in the channel model's original import context. -/
elab "capacitySeparationStatement%" : term => do
  return (← Lean.getConstInfo ``Nonadditivity.ActualPair.statement).type.bindingDomain!

theorem unassistedClassicalCapacitySeparation : capacitySeparationStatement% := by
  obtain ⟨p,hp,big⟩ := QualitativeParameters.exists_prime
  letI : Fact p.Prime := ⟨hp⟩
  let Q := Classical.choice (bounds p big)
  obtain ⟨A,ε,he,tail⟩ := FixedShortfall.charts p big Q
  have slack := ((UniformRadial.slack_tendsto p).comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (half_pos he)
  obtain ⟨j,short,hj⟩ := (tail.and slack).exists
  let h := Nat.sqrt p
  have hh : 0<h := Nat.sqrt_pos.mpr hp.pos
  have hhp : h≤p := Nat.sqrt_le_self p
  have lo : 0≤Q.l := by linarith only [Q.retention_lo]
  have hi : Q.l≤1 := by linarith only [Q.retention_hi]
  apply ActualPair.separate (A j) Q (Nat.succ_pos _) ε (UniformRadial.slack p (j+1))
    he hj.le hh hhp lo hi short
  · intro n
    simpa only [Q.k_eq] using SubsetCapacity.chart_all_powers (A j) hh hhp n Q.u
      (by simpa only [Q.root_eq] using Q.u_eq) Q.u_pos.le Q.u_lt_one.le
  · exact PhysicalBell.chart (A j) hh hhp Q.l lo hi

end Nonadditivity
