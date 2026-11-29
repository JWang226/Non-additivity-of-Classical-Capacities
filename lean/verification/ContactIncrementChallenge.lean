import Nonadditivity.Channels
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
open Nonadditivity.Entropy Nonadditivity.Channels
open scoped Matrix ComplexOrder
noncomputable section
namespace FrozenContact
def binaryKL (v w : ℝ) := v*Real.log (v/w) + (1-v)*Real.log ((1-v)/(1-w))
def mean {m : ℕ} (f : (Fin m → Bool) → ℝ) (v : ℝ) :=
  ∑ b, (∏ i, if b i then v else 1-v) * f b
variable {d : Type*} [Fintype d] [DecidableEq d]
def channel {m p : ℕ} [NeZero p] (b : Fin m → Bool) (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) :=
  KrausChannel.uniformUnitary (fun y : Fin m → ZMod p => U (fun i => if b i then 0 else y i))
def logState (a : DensityMatrix d) : Matrix d d ℂ :=
  Unitary.conjStarAlgAut ℂ _ a.positive.isHermitian.eigenvectorUnitary
    (Matrix.diagonal fun i => ((Real.log (a.weights i)):ℂ))
def divergence (a b : DensityMatrix d) := (a.matrix*(logState a-logState b)).trace.re
end FrozenContact
open FrozenContact
theorem Nonadditivity.Verification.contactDivergence {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (ρ : DensityMatrix d) (k u l z η δ : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1)
    (hl : l = u*(1+k*u)/(1+k*u^2)) (hz : 0 < z) (hzl : z < l) (hl1 : l < 1)
    (radial : (∑ v, u^(Finset.univ.filter (fun i => v i ≠ 0)).card * Complex.normSq
      (ρ.matrix * W v).trace) ≤ Real.exp ((m:ℝ) * (Real.log (1+k*u^2)/2+η)))
    (near : (m:ℝ) * (binaryKL l u + Real.log (1+k*u^2)/2-δ) ≤
      mean (fun b => Real.log (Fintype.card d)-((FrozenContact.channel b U).output ρ).vonNeumann) l) :
    let s := fun b => (FrozenContact.channel b U).output ρ
    (1-l)*(m:ℝ)*(Real.log (1+k*u) - ((δ+η)/z + z/(l*(1-l)))) ≤
      mean (fun b => ∑ i, if b i then 0 else FrozenContact.divergence (s (Function.update b i true)) (s b)) l := by
  sorry
