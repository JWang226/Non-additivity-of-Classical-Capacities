import CapacityGap.MaskedPurity
import CapacityGap.MaskAction

/-! Composition of the physical erasures on a trace-orthogonal Weyl basis. -/
noncomputable section
namespace Nonadditivity.MaskIntersection
open Channels Entropy
open scoped Matrix

theorem eq_of_coefficients {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
    [Fintype V] [Nonempty V] [DecidableEq V] (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (X Y : Matrix d d ℂ) (h : ∀ i, (X * W i).trace = (Y * W i).trace) : X = Y := by
  classical
  let D : ℂ := Fintype.card d
  have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast Fintype.card_ne_zero
  have coordinate (c : V → ℂ) (i : V) :
      ((∑ j, c j • (W j)ᴴ) * W i).trace = D * c i := by
    simp [Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, horth, smul_eq_mul, mul_ite, D, mul_comm]
  have hli : LinearIndependent ℂ (fun j => (W j)ᴴ) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc i
    have hi := coordinate c i
    rw [hc, Matrix.zero_mul, Matrix.trace_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hd
  have hdim : Fintype.card V = Module.finrank ℂ (Matrix d d ℂ) := by
    simpa [Module.finrank_matrix, pow_two] using hcard
  let B := basisOfLinearIndependentOfCardEqFinrank hli hdim
  have hB : ⇑B = fun i => (W i)ᴴ := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have H (Z : Matrix d d ℂ) (i : V) : (Z * W i).trace = D * B.repr Z i := by
    have e : ∑ j, B.repr Z j • (W j)ᴴ = Z := by simpa [hB] using B.sum_repr Z
    have hh := coordinate (B.repr Z) i
    rwa [e] at hh
  apply B.repr.injective
  ext i
  exact mul_left_cancel₀ hd ((H X i).symm.trans ((h i).trans (H Y i)))

variable {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d] {p m : ℕ} [NeZero p]
local notation "V" => Fin m → ZMod p

theorem compose (U : V → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (a b : Fin m → Bool) (ρ : DensityMatrix d) :
    (MaskAction.conditionalChannel a U).output ((MaskAction.conditionalChannel b U).output ρ) =
    (MaskAction.conditionalChannel (fun i => a i && b i) U).output ρ := by
  apply DensityMatrix.ext
  apply eq_of_coefficients W hcard horth
  change ∀ v, (((MaskAction.conditionalChannel a U).map ((MaskAction.conditionalChannel b U).map ρ.matrix)) * W v).trace =
    (((MaskAction.conditionalChannel (fun i => a i && b i) U).map ρ.matrix) * W v).trace
  intro v
  simp only [MaskAction.conditional_coefficient U W hconj, Bool.and_eq_true]
  have pair : (∀ i, v i ≠ 0 → a i = true ∧ b i = true) ↔
      ((∀ i, v i ≠ 0 → a i = true) ∧ ∀ i, v i ≠ 0 → b i = true) :=
    ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
     fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  simp only [pair, ite_and]

end Nonadditivity.MaskIntersection
