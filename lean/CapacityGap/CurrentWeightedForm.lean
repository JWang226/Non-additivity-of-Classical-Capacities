import CapacityGap.CatalogueSharpForm
import CapacityGap.NonadditiveListForms

/-! Product-of-row-distributions test for Schur complements at ln(p) ≥ 336. -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm
open scoped Classical

/-- Uniform in all row laws, including laws conditioned on previous answers. -/
def WeightedRecovers {X Y : Type*} [Fintype X] [Fintype Y] {q : ℕ}
    (f : Fin q → X → Y) (p B : ℕ) : Prop :=
  ∀ ν : Fin q → Y → ℝ, (∀ i y, 0 ≤ ν i y) → (∀ i, ∑ y, ν i y = 1) →
    (univ.filter fun x => (2*(p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, ν i (f i x)).card ≤ B

def weightedRankCutoff (p : ℕ) : ℕ := ⌈200*(p:ℝ)/Real.log p⌉₊

def weightedWordCutoff (p : ℕ) : ℕ := p ^ weightedRankCutoff p

/-- A coloring records a core, added coordinates, and queried coordinates.
The matrix acts in the natural order on each of these sets. -/
def OnWeightedForm {p m : ℕ} [Fact p.Prime] (J : UpperPairs (Fin m) → ZMod p) (B : ℕ) : Prop :=
  ∀ a : Fin m → Fin 4,
    0.47 * (m : ℝ) ≤ (positions a 2).card →
    ((positions a 1).card : ℝ) * Real.log p ≤ 7.515 * m →
    IsUnit (coreDet J (positions a 0)) →
    WeightedRecovers (fun i x => ((residual J (positions a 2) (positions a 1)
      (positions a 0)).toLin' x) i) p B

def weightedExceptional (p m : ℕ) [Fact p.Prime] : Finset (UpperPairs (Fin m) → ZMod p) :=
  univ.filter fun J => ¬OnWeightedForm J (weightedWordCutoff p)

end Nonadditivity.NonadditiveList
namespace Nonadditivity.DeterministicCatalogue
open DeterministicFrequency
open scoped Matrix.Norms.L2Operator

/-- The simultaneous norm, mean nullity, and weighted row tests. -/
def CurrentPasses {p b : ℕ} [Fact p.Prime] (α l : ℝ) (J : Forms p b) : Prop :=
  ‖RandomMoment.radialOperator J α‖ ≤ sharpNormThreshold p b α ∧
  NonadditiveMeanRadicalProbability.meanRadical J l ≤ Real.sqrt b ∧
  NonadditiveList.OnWeightedForm J (NonadditiveList.weightedWordCutoff p)

end Nonadditivity.DeterministicCatalogue
