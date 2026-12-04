import CapacityGap.CatalogueRounding
import CapacityGap.CatalogueCharacteristic
import CapacityGap.CatalogueWideTheorem
import CapacityGap.OneShotWideParameters
import CapacityGap.OneShotPhysicalCode
import CapacityGap.OneShotError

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
  intro q two xs P Q readout m g W ε
  let j := OneShotParameters.dimension p (2*H) q.l W g
  obtain ⟨code, hcode⟩ := OneShot.exists_physical_code
    (scheduledCoordinates H two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])) (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi]) j
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have params := OneShotParameters.wide_parameters q big
  have error (u : Fin j → ZMod p) := (hcode u).trans
    (OneShot.code_error_of_margin (m := 2*H) q (g:=g) (by dsimp [g]; positivity) params.1 params.2)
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
  have scale := wide_double_shortfall (p:=p) big
  have fullGap : m*(1/(p:ℝ)) ≤ m*sharpShortfall p/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg (2*H) : 0≤m),
      show m*(2/(p:ℝ))=2*(m*(1/(p:ℝ))) by ring]
  have separate := (add_le_add_right fullGap (P.regularizedHolevo + Q.regularizedHolevo)).trans
    (catalogue_all_blocklengths p H big size).2.2.1
  change P.regularizedHolevo + Q.regularizedHolevo + m*(1/(p:ℝ)) ≤ m*(q.l*W) at separate
  have round := catalogue_rounding (p:=p) (H:=H) big size
  have bits : QIT.log2 (Fintype.card (Fin j → ZMod p)) = (j:ℝ)*QIT.log2 p := by
    simp [QIT.log2, Real.log_pow]; ring
  rw [bits]
  change QIT.log2 p ≤ m/(4*(p:ℝ)) at round
  dsimp only [g] at rate
  simp only [div_eq_mul_inv,mul_inv_rev] at rate round separate ⊢
  linarith only [rate,round,separate]

/-- Corollary 2 at the simpler cutoff stated in the Letter. -/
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
      ∀ u, (∑ o, readout.law (encode u) o * (if decode o = some u then 0 else 1)) ≤ ε :=
  catalogue_one_shot p H big ((wide_threshold_le_letter big).trans size)

end Nonadditivity.DeterministicCatalogue
