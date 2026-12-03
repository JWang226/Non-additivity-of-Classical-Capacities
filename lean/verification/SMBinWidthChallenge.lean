import Nonadditivity.AdjointPurity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ

abbrev basis (a : DensityMatrix d) := a.positive.isHermitian.eigenvectorUnitary

def spectral (U : unitary (Mat d)) (f : d → ℝ) : Mat d :=
  Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i => (f i : ℂ))

def root (a : DensityMatrix d) : Mat d := spectral (basis a) (fun i => Real.sqrt (a.weights i))
def logState (a : DensityMatrix d) : Mat d := spectral (basis a) (Real.log ∘ a.weights)
/-- Umegaki trace formula in nats; its use below requires support inclusion. -/
def relativeEntropy (a b : DensityMatrix d) : ℝ :=
  (a.matrix * (logState a - logState b)).trace.re

def mix (U V : unitary (Mat d)) (i j : d) : ℝ :=
  Complex.normSq (((star U * V : unitary (Mat d)) : Mat d) i j)

def invRoot (b : DensityMatrix d) : Mat d :=
  spectral (basis b) (fun j => (Real.sqrt (b.weights j))⁻¹)

def collision (a b : DensityMatrix d) : ℝ :=
  let B := root a * invRoot b * root a
  (B*B).trace.re

end Nonadditivity.Affinity
namespace Nonadditivity.SMBinWidth
open Affinity Entropy
open scoped MatrixOrder ComplexOrder
def defect (x : ℝ) := Real.exp (Real.log 2 * x / 2) - 1 - Real.log 2 * x / 2

def width (m : ℕ) (Δ : ℝ) := max (m:ℝ)⁻¹ (Real.sqrt (Real.sqrt (25*Δ)))

theorem clipped_sq (x : ℝ) : (min |x| 1)^2 ≤ 25 * defect x := by
  sorry

theorem mean_match {I : Type*} [Fintype I] (w ξ : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) {m : ℕ} (hm : 0 < m) {Δ : ℝ}
    (hd : ∑ i, w i * defect (ξ i) ≤ Δ) (hsmall : width m Δ ≤ 1) :
    1 - width m Δ ≤ ∑ i, w i * max (1 - |ξ i| / width m Δ) 0 := by
  sorry

theorem width_vanish {m : ℕ → ℕ} {Δ : ℕ → ℝ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hd : Filter.Tendsto Δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => width (m n) (Δ n)) Filter.atTop (nhds 0) := by
  sorry

variable {d : Type*} [Fintype d] [DecidableEq d]
def pairMass (a b : DensityMatrix d) (r : d × d) : ℝ :=
  a.weights r.1 * mix (basis a) (basis b) r.1 r.2

def mismatch (a b : DensityMatrix d) (K : ℝ) (r : d × d) : ℝ :=
  (Real.log (a.weights r.1) - Real.log (b.weights r.2) - Real.log K) / Real.log 2

theorem spectral_mean_match {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (a b : I → DensityMatrix d) {K : ℝ} (_hK : 0 < K)
    (dom : ∀ i, ∃ M : ℝ, (a i).matrix ≤ M • (b i).matrix)
    {m : ℕ} (hm : 0 < m) {Δ : ℝ} (hsmall : width m Δ ≤ 1)
    (hd : ∑ i, w i * (Real.exp (-Real.log K/2) * Real.sqrt (collision (a i) (b i)) - 1 -
      (relativeEntropy (a i) (b i) - Real.log K)/2) ≤ Δ) :
    1-width m Δ ≤ ∑ i, w i * ∑ r, pairMass (a i) (b i) r *
      max (1 - |mismatch (a i) (b i) K r| / width m Δ) 0 := by
  sorry

end Nonadditivity.SMBinWidth
