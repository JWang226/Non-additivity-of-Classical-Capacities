import CapacityGap.QualitativeParameters
import CapacityGap.DeterministicEntropyTrial
import CapacityGap.CatalogueSharpParameters
import CapacityGap.CurrentWeightedForm

noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative Entropy Finset DeterministicCatalogue
open scoped Classical Matrix ComplexOrder
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem wide_mask_deficit (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (Q : QualitativeParameters.Bounds p) (big : 336≤Q.L) (hm : 0<m) (hn : 0<n)
    (large : 2*sharpHalfWidth p ≤ m) (ρ : DensityMatrix d) (η : ℝ) (hη : 0≤η)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J (NonadditiveList.weightedWordCutoff p))
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2))) :
    mean (deficit (system A h₂ Y hd) ρ) Q.l ≤ ((n*m:ℕ):ℝ)*
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 + η - Real.log 2*sharpShortfall p) := by
  sorry

end Nonadditivity.DeterministicEntropy.Physical
