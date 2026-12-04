import CapacityGap.CatalogueSharpParameters
import CapacityGap.DeterministicReadout
import CapacityGap.QualitativeWideParameters
import CapacityGap.CatalogueCharacteristic

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Operational RegularizedHolevo

/-- A code for one joint channel use. Each individual message satisfies the
error bound under the physical Born law. All logarithms in the rates are base two. -/
theorem catalogue_one_shot (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.wide_bounds p big)
    let two : (2 : ZMod p) ≠ 0 := odd_characteristic big
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let readout := orderedReadout two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi]) xs
    let m : ℝ := (2*H : ℕ)
    let g := 1/(2*(p : ℝ))
    let W := QIT.log2 ((p : ℝ)/Nat.sqrt p)
    let ε := Real.exp (-m*g^2/(8*W^2)) + (2 : ℝ)^(-m*g/4)
    ∃ j : ℕ, ∃ encode : (Fin j → ZMod p) → readout.Message,
      ∃ decode : readout.Outcome → Option (Fin j → ZMod p),
      P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p : ℝ)) ≤
        QIT.log2 (Fintype.card (Fin j → ZMod p)) ∧
      ∀ u, (∑ o, readout.law (encode u) o * (if decode o = some u then 0 else 1)) ≤ ε := by
  sorry

theorem catalogue_letter_one_shot (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : (period p ((p^2+1)/2))^2 ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.wide_bounds p big)
    let two : (2 : ZMod p) ≠ 0 := odd_characteristic big
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let readout := orderedReadout two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi]) xs
    let m : ℝ := (2*H : ℕ)
    let g := 1/(2*(p : ℝ))
    let W := QIT.log2 ((p : ℝ)/Nat.sqrt p)
    let ε := Real.exp (-m*g^2/(8*W^2)) + (2 : ℝ)^(-m*g/4)
    ∃ j : ℕ, ∃ encode : (Fin j → ZMod p) → readout.Message,
      ∃ decode : readout.Outcome → Option (Fin j → ZMod p),
      P.regularizedHolevo + Q.regularizedHolevo + m/(2*(p : ℝ)) ≤
        QIT.log2 (Fintype.card (Fin j → ZMod p)) ∧
      ∀ u, (∑ o, readout.law (encode u) o * (if decode o = some u then 0 else 1)) ≤ ε := by
  sorry

end Nonadditivity.DeterministicCatalogue
