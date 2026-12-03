import CapacityGap.DeterministicCatalogueChannels
import CapacityGap.NonadditiveAdmissibleRates

/-! Recovery frames for the exact local Weyl representations in the Kraus products. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open LocalChart DeterministicFrequency

variable {p : ℕ} [Fact p.Prime]

private theorem hasCore (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : Passes q.u q.l (upper p a.form)) :
    ∃ C : (Fin a.size → Bool) → Finset (Fin a.size), (∀ b, Collision.trueSites b ⊆ C b) ∧
      (∀ b, CoreCompletion.radical a.bilinear
        (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin a.size)) (C b)) = ⊥) ∧
      MaskDerivative.mean (NonadditiveMeanCore.added C) q.l ≤ Real.sqrt a.size := by
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  obtain ⟨C,inc,reg,h⟩ := NonadditiveMeanCore.complete_of_mean a.bilinear
    (ChartCore.matrix_isAlt _ two).isRefl a.nondegenerate.1 hl ok.2.1
  refine ⟨C,inc,reg,?_⟩
  have h₁ := h 1
  rwa [NonadditiveMeanCore.block_mean C inc, Nat.cast_one, one_mul, one_mul] at h₁

/-- Only the mask completion is chosen here. The form, basis, physical Weyl
representation and list cutoff are inherited from the specified passing block. -/
def frame (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : Passes q.u q.l (upper p a.form)) : RecoveryFrame p a.size where
  J := upper p a.form
  R := Fin (p^(a.size/2))
  two_ne_zero := two
  regular_form := a.nondegenerate
  physical := a.weyl two
  cardinality := Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size, two_mul]⟩
  C := (hasCore a two q ok).choose
  contains := (hasCore a two q ok).choose_spec.1
  core_regular := (hasCore a two q ok).choose_spec.2.1
  wordCount := NonadditiveList.wordCutoff p
  wordCount_pos := pow_pos (Fact.out : p.Prime).pos _
  lists := NonadditiveList.frame_lists ok.2.2

theorem frame_mean (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : Passes q.u q.l (upper p a.form)) :
    MaskDerivative.mean (NonadditiveMeanCore.added (frame a two q ok).C) q.l ≤ Real.sqrt a.size :=
  (hasCore a two q ok).choose_spec.2.2

end Nonadditivity.DeterministicCatalogue
