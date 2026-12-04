import CapacityGap.DeterministicRevisedSeparation
import CapacityGap.DeterministicEntropyGap
import CapacityGap.DeterministicReadout

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo ActualConsequences NonadditiveEntropy

/-- The receiver measures the outputs of the explicit pair once. The Born-rule
mutual information of that decoder exceeds both separately regularized rates
by the stated margin, for every eligible dimension. -/
theorem revised_measured_gap (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : (period p ((p^128+1)/2))^2 ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.bounds p big)
    let two : (2 : ZMod p) ≠ 0 := NonadditiveForm.two_ne_zero (by linarith only [big])
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let readout := orderedReadout two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi]) xs
    let m : ℝ := (2*H : ℕ)
    readout.information = m * (q.l * QIT.log2 ((p : ℝ)/Nat.sqrt p)) ∧
    P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p : ℝ)^12) ≤
      readout.information := by
  intro q two xs P Q readout m
  have measured := scheduled_readout_information p H two q.l
    (by linarith only [q.retention_lo]) (by linarith only [q.retention_hi])
  refine ⟨measured, ?_⟩
  exact (revised_all_blocklengths p H big size).2.2.1.trans measured.ge

/-- The explicit scheduled pair has all three additivity gaps in bits, with the
same dimension-dependent lower bound. -/
theorem revised_three_gaps (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : (period p ((p^128+1)/2))^2 ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.bounds p big)
    let two : (2 : ZMod p) ≠ 0 := NonadditiveForm.two_ne_zero (by linarith only [big])
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let J := tensorChannel P Q
    let loss := minimumEntropyBits P.channel + minimumEntropyBits Q.channel -
      minimumEntropyBits J.channel
    let gap := m/(2*(p : ℝ)^12)
    J.chi - P.chi - Q.chi = loss ∧
      gap ≤ J.regularizedHolevo - P.regularizedHolevo - Q.regularizedHolevo ∧
      gap ≤ J.chi - P.chi - Q.chi ∧ gap ≤ loss := by
  intro q two xs P Q m J loss gap
  have h := (revised_all_blocklengths p H big size).2.2
  have margin : P.regularizedHolevo + Q.regularizedHolevo + gap ≤ J.chi := h.1.trans h.2
  have eq : J.chi - P.chi - Q.chi = loss := product_entropy_gap xs two q.l _ _
  have hol : gap ≤ J.chi - P.chi - Q.chi := by
    linarith only [margin, P.chi_le_regularizedHolevo, Q.chi_le_regularizedHolevo]
  exact ⟨eq, by linarith only [margin, J.chi_le_regularizedHolevo], hol, hol.trans eq.le⟩

end Nonadditivity.DeterministicCatalogue
