import CapacityGap.CurrentWeightedForm
import CapacityGap.DeterministicChannels
import CapacityGap.NonadditiveMeanCore
import CapacityGap.RecoveryFrame

/-! Core frames for the exact Weyl realizations of the 336 catalogue.
The row-query estimate separately receives the sharp list bound on the
regular query blocks and arbitrary conditional row laws. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset LocalChart DeterministicFrequency

variable {p : ℕ} [Fact p.Prime]

private theorem currentCore (a : WeylBlock p) (two : (2:ZMod p) ≠ 0)
    (q : QualitativeParameters.Bounds p) (ok : CurrentPasses q.u q.l (upper p a.form)) :
    ∃ C : (Fin a.size → Bool) → Finset (Fin a.size), (∀ b, Collision.trueSites b ⊆ C b) ∧
      (∀ b, CoreCompletion.radical a.bilinear
        (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin a.size)) (C b)) = ⊥) ∧
      MaskDerivative.mean (NonadditiveMeanCore.added C) q.l ≤ Real.sqrt a.size := by
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  obtain ⟨C,inc,reg,h⟩ := NonadditiveMeanCore.complete_of_mean a.bilinear
    (ChartCore.matrix_isAlt _ two).isRefl a.nondegenerate.1 hl ok.2.1
  refine ⟨C,inc,reg,?_⟩
  have one := h 1
  rwa [NonadditiveMeanCore.block_mean C inc, Nat.cast_one, one_mul, one_mul] at one

/-- Physical frame built from the same form and Weyl table as each channel.
The structural list field also covers unused colorings, with the alphabet's
trivial full-word count. The query estimate uses the separate bound below. -/
def currentFrame (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : CurrentPasses q.u q.l (upper p a.form)) : RecoveryFrame p a.size where
  J := upper p a.form
  R := Fin (p^(a.size/2))
  two_ne_zero := two
  regular_form := a.nondegenerate
  physical := a.weyl two
  cardinality := Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size,two_mul]⟩
  C := (currentCore a two q ok).choose
  contains := (currentCore a two q ok).choose_spec.1
  core_regular := (currentCore a two q ok).choose_spec.2.1
  wordCount := p^a.size
  wordCount_pos := pow_pos (Fact.out : p.Prime).pos _
  lists := by
    intro c _ D _
    exact (Finset.card_le_univ _).trans (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _)))

theorem current_frame_mean (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : CurrentPasses q.u q.l (upper p a.form)) :
    MaskDerivative.mean (NonadditiveMeanCore.added (currentFrame a two q ok).C) q.l ≤ Real.sqrt a.size :=
  (currentCore a two q ok).choose_spec.2.2

theorem current_frame_lists (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : CurrentPasses q.u q.l (upper p a.form)) :
    NonadditiveList.OnWeightedForm (currentFrame a two q ok).J (NonadditiveList.weightedWordCutoff p) := ok.2.2

end Nonadditivity.DeterministicCatalogue
