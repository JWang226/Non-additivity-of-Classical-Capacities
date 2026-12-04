import CapacityGap.DeterministicRevisedSeparation
import CapacityGap.OneShotPhysicalCode
import CapacityGap.OneShotError

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

/-- A code for one joint channel use. Each individual message satisfies the
error bound under the physical Born law. All logarithms in the rates are base two. -/
theorem revised_one_shot (p H : ℕ) [Fact p.Prime]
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
    let g := 1/(2*(p : ℝ)^12)
    let W := QIT.log2 ((p : ℝ)/Nat.sqrt p)
    let ε := Real.exp (-m*g^2/(8*W^2)) + (2 : ℝ)^(-m*g/4)
    ∃ j : ℕ, ∃ encode : (Fin j → ZMod p) → readout.Message,
      ∃ decode : readout.Outcome → Option (Fin j → ZMod p),
      P.regularizedHolevo + Q.regularizedHolevo + m/(4*(p : ℝ)^12) - QIT.log2 p ≤
        QIT.log2 (Fintype.card (Fin j → ZMod p)) ∧
      ∀ u, (∑ o, readout.law (encode u) o * (if decode o = some u then 0 else 1)) ≤ ε := by
  intro q two xs P Q readout m g W ε
  let j := OneShotParameters.dimension p (2*H) q.l W g
  obtain ⟨code, hcode⟩ := OneShot.exists_physical_code
    (scheduledCoordinates H two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])) (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi]) j
  have error (u : Fin j → ZMod p) := (hcode u).trans (OneShot.code_error_bound (m := 2*H) q big)
  refine ⟨j, code.encode, code.decide, ?_, ?_⟩
  swap
  · intro u
    apply le_trans _ (error u)
    apply le_of_eq
    unfold OneShot.PhysicalCode.error
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : code.decide o = some u <;> simp [h, readout, xs]
  have rate := OneShotParameters.dimension_rate p (2*H) (Fact.out : p.Prime).two_le q.l W g
  change m*(q.l*W-g/2)-QIT.log2 p ≤ (j:ℝ)*QIT.log2 p at rate
  have separate := (revised_all_blocklengths p H big size).2.2.1
  change P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p:ℝ)^12) ≤ m*(q.l*W) at separate
  have bits : QIT.log2 (Fintype.card (Fin j → ZMod p)) = (j:ℝ)*QIT.log2 p := by
    simp [QIT.log2, Real.log_pow]; ring
  rw [bits]
  have full : m/(2*(p:ℝ)^12) = m*g := by dsimp only [g]; ring
  have half : m/(4*(p:ℝ)^12) = m*g/2 := by
    dsimp only [g]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [full] at separate
  rw [half]
  linarith only [separate,rate]

end Nonadditivity.DeterministicCatalogue
