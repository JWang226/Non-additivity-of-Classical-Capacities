import CapacityGap.EntropyTwirl
import CapacityGap.MaskIntersection
import CapacityGap.MaskDerivative
import CapacityGap.Collision

/-! The Bernoulli entropy deficit of the physical masked Kraus channel. -/
noncomputable section
namespace Nonadditivity.MaskConvexity
open Channels Entropy MaskDerivative
open scoped Matrix
variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

/-- The coefficient and phase assumptions refer to one family of physical
unitaries on the full input space. The density matrix is arbitrary. -/
theorem deficit_supermodular (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (ρ : DensityMatrix d) :
    let f := fun b => Real.log (Fintype.card d)-((MaskAction.conditionalChannel b U).output ρ).vonNeumann
    ∀ i j b, i ≠ j → 0 ≤ increment (increment f i) j b := by
  let E (b : Fin m → Bool) := (MaskAction.conditionalChannel b U).output
  dsimp only
  intro i j b hij
  let a (k : Fin m) := decide (k ≠ i)
  let c (k : Fin m) := decide (k ≠ j)
  let sites (x y : Bool) := Function.update (Function.update b j y) i x
  let A (y : V) := U (MaskAction.erase a y)
  let C (y : V) := U (MaskAction.erase c y)
  have commute (x y : V) (s : DensityMatrix d) :
      (s.unitaryConjugate (A x)).unitaryConjugate (C y) =
      (s.unitaryConjugate (C y)).unitaryConjugate (A x) := by
    have h : ∀ (g k : V), Collision.translate U g (Collision.translate U k s.matrix) =
        Collision.translate U k (Collision.translate U g s.matrix) := by
      intro g k
      rw [Collision.translate_add U hmul, Collision.translate_add U hmul, add_comm g k]
    apply DensityMatrix.ext
    exact h _ _
  have hi (y : Bool) : (fun k => a k && sites true y k) = sites false y := by
    funext k
    by_cases h : k = i
    · subst k; simp [a, sites]
    · simp [a, sites, h, Function.update_of_ne]
  have hj (x : Bool) : (fun k => c k && sites x true k) = sites x false := by
    funext k
    by_cases h : k = j
    · subst k; simp [c, sites, hij.symm, Function.update_of_ne]
    · by_cases h' : k = i
      · subst k; simp [c, sites, hij]
      · simp [c, sites, h, h', Function.update_of_ne]
  have er_i (y) : EntropyTwirl.twirl A (E (sites true y) ρ) = E (sites false y) ρ :=
    (MaskIntersection.compose U W hcard horth hconj a _ ρ).trans (congrArg (fun u => E u ρ) (hi y))
  have er_j (x) : EntropyTwirl.twirl C (E (sites x true) ρ) = E (sites x false) ρ :=
    (MaskIntersection.compose U W hcard horth hconj c _ ρ).trans (congrArg (fun u => E u ρ) (hj x))
  have ssa := EntropyTwirl.commutingTwirlEntropy A C commute (E (sites true true) ρ)
  simp only [er_j, er_i] at ssa
  change 0 ≤ ((Real.log _ - (E (sites true true) ρ).vonNeumann) - (Real.log _ - (E (sites false true) ρ).vonNeumann)) -
    ((Real.log _ - (E (sites true false) ρ).vonNeumann) - (Real.log _ - (E (sites false false) ρ).vonNeumann))
  linarith only [ssa]

theorem deficit_convex (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (ρ : DensityMatrix d) :
    ConvexOn ℝ (Set.Icc 0 1) (mean (fun b => Real.log (Fintype.card d) -
      ((MaskAction.conditionalChannel b U).output ρ).vonNeumann)) := by
  exact mean_convex _ (deficit_supermodular U W hcard horth hconj hmul ρ)

end Nonadditivity.MaskConvexity
