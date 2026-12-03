import CapacityGap.DeterministicChannelsPassing
import CapacityGap.DeterministicCatalogueKept

/-! The separate dilation capacity for the passing part of the scheduled catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open RegularizedHolevo

/-- No purity or entropy hypothesis is needed for the ordered retained factors.
The predicate used only to select those factors supplies the Weyl norm estimate. -/
theorem kept_dilation_rate {p H : ℕ} [Fact p.Prime] (wide : 1 < halfWidth p H)
    (two : (2 : ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p) (s : ℕ) :
    let b := 2 * halfWidth p H
    let kept := (orderedBlocks p H).filter (fun a => !blockBad q.u q.l a)
    normalizedPowerHolevo (dilationProduct kept two).channel s ≤
      (G p H q.u q.l : ℝ) * (QIT.log2 (1 + ((p : ℝ)-1)*q.u^2)/2 +
        2*(b : ℝ)^(-(1/8 : ℝ))) := by
  intro b kept
  obtain ⟨n,A,he,ok,cnt⟩ := kept_presentation H wide q.u q.l
  change kept = _ at he
  rw [he, ← cnt]
  exact passing_dilation_rate two q (by omega) A ok s

end Nonadditivity.DeterministicCatalogue
