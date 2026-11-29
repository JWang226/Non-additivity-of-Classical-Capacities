import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FrozenWeyl

abbrev Coords (p m : ℕ) := Fin m → ZMod p
abbrev Pairs (m : ℕ) := {e : Fin m × Fin m // e.1 < e.2}

def alternating {p m : ℕ} (J : Pairs m → ZMod p) (v w : Coords p m) : ZMod p :=
  ∑ e, J e * (v e.val.1 * w e.val.2 - v e.val.2 * w e.val.1)

def regular {p m : ℕ} [NeZero p] (J : Pairs m → ZMod p) (z : ℝ) :
    Matrix (Coords p m) (Coords p m) ℂ :=
  ∑ v : Coords p m, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
    Matrix.of (fun a b : Coords p m => if a = v + b then ZMod.stdAddChar (alternating J v b) else 0)

end FrozenWeyl

theorem Nonadditivity.Verification.doubledNorm {p m : ℕ} [Fact p.Prime]
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (J : FrozenWeyl.Pairs m → ZMod p) (W : FrozenWeyl.Coords p m → Matrix d d ℂ)
    (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
    (hmul : ∀ v w, W v * W w = ZMod.stdAddChar (FrozenWeyl.alternating J v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v) = (W v)ᴴ)
    (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0) (z : ℝ) :
    ‖∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
      ((W v) ⊗ₖ (W v)ᴴ)‖ = ‖FrozenWeyl.regular J z‖ := by
  sorry
