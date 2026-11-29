import Nonadditivity.Entropy
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Sigma

open Nonadditivity.Entropy
open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FrozenMask

def tensor {d V : Type*} {n : ℕ} (W : V → Matrix d d ℂ) (x : Fin n → V) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun a b => ∏ i, W (x i) (a i) (b i)

def support {m n : ℕ} {V : Type*} (s : V → Finset (Fin m)) (x : Fin n → V) : Finset (Fin (n*m)) :=
  (Finset.univ.sigma (fun i => s (x i))).map
    (((Equiv.sigmaEquivProd (Fin n) (Fin m)).trans finProdFinEquiv).toEmbedding)

end FrozenMask

theorem Nonadditivity.Verification.allBlockMaskEntropy
    {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
    [Fintype V] [Nonempty V] [DecidableEq V] {m : ℕ} (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (s : V → Finset (Fin m)) {v w L : ℝ}
    (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hHerm : (∑ i, ((w ^ (s i).card : ℝ) : ℂ) • (W i ⊗ₖ (W i)ᴴ)).IsHermitian)
    (hSpec : ‖∑ i, ((w ^ (s i).card : ℝ) : ℂ) • (W i ⊗ₖ (W i)ᴴ)‖ ≤ Real.exp L)
    (n : ℕ) (ρ : DensityMatrix (Fin n → d)) (σ : (Fin (n*m) → Bool) → DensityMatrix (Fin n → d))
    (hmask : ∀ b (x : Fin n → V), ((σ b).matrix * FrozenMask.tensor W x).trace =
      if ∀ j ∈ FrozenMask.support s x, b j = true then (ρ.matrix * FrozenMask.tensor W x).trace else 0) :
    (∑ b, (∏ i, if b i then v else 1-v) *
      (Real.log (Fintype.card (Fin n → d)) - (σ b).vonNeumann)) ≤
      ((n*m : ℕ) : ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + n * L := by
  sorry
