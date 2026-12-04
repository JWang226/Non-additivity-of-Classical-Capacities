import CapacityGap.QueryLaw
import CapacityGap.PhysicalSprinkling

noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Affinity Entropy PhysicalSprinkling SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

theorem shift_on_queries {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    (L : (Fin N → Bool) → Fin N → Mat d) (err : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) P.U).map (L b i)=L b i)
    (l t k : ℝ) (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hN : 0<N)
    (c₀ : ℝ) (hc₀ : 0<c₀) (mq : 0<average C l t (fun _ _ _ => 1)) :
    let mask := fun b c => joinMask (bits (C b)) c
    let D := fun b c i => relativeEntropy (state P ρ (Function.update (mask b c) i true)) (state P ρ (mask b c))
    let raw := fun b _ i => 1-((state P ρ (Function.update b i true)).matrix*L b i).trace.re
    let count := average C l t (fun _ _ _ => 1)
    (∀ b c i, mask b c i=false → (k/(p:ℝ))*(1-err b c i) =
      (L b i*CFC.sqrt (state P ρ (mask b c)).matrix*L b i*CFC.sqrt (state P ρ (mask b c)).matrix).trace.re) →
    Real.exp (-Real.log 2*(average C l t D / count / Real.log 2) -
      2*Real.log (1+c₀)*(average C l t raw/count)) - (1+2*c₀)/c₀^2 ≤
        (k/(p:ℝ))*(1-average C l t err/count) := by
  sorry

end Nonadditivity.DeterministicEntropy.Physical
