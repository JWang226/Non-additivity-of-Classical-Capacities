import CapacityGap.RandomForm
import CapacityGap.Flagged
import CapacityGap.Tilt
import Nonadditivity.Channels

/-! Fourier action of a uniform displacement on the coordinates omitted by a mask. -/
noncomputable section
namespace Nonadditivity.MaskAction
open scoped Matrix

variable {p m : ℕ} [NeZero p]

def erase (b : Fin m → Bool) (x : Fin m → ZMod p) : Fin m → ZMod p :=
  fun i => if b i then 0 else x i

/-- Averaging the characters of the unreported displacements retains exactly
the labels supported on the mask. This includes empty and full masks. -/
theorem maskedCharacter (b : Fin m → Bool) (v : Fin m → ZMod p) :
    (∑ y, ZMod.stdAddChar (∑ i, erase b y i * v i)) /
      (Fintype.card (Fin m → ZMod p) : ℂ) =
      if ∀ i, v i ≠ 0 → b i = true then 1 else 0 := by
  have term (y : Fin m → ZMod p) (i : Fin m) :
      erase b y i * v i = y i * erase b v i := by cases hb : b i <;> simp [erase, hb]
  simp_rw [term, RandomForm.average_linear_character]
  congr 1
  apply propext
  constructor
  · intro h i hi
    specialize h i
    cases hb : b i <;> simp_all [erase]
  · intro h i
    by_cases hz : v i = 0
    · simp [erase, hz]
    · simp [erase, h i hz]

open Channels

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The channel conditional on a fixed mask. Its Kraus index is a full random
word whose retained displacement coordinates are set to zero. -/
def conditionalChannel (b : Fin m → Bool) (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) :=
  KrausChannel.uniformUnitary (fun y => U (erase b y))

/-- For any displacement representation with the Weyl conjugation law, the
actual Kraus map multiplies the trace coefficients by the mask indicator. -/
theorem conditional_coefficient (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (b : Fin m → Bool) (X : Matrix d d ℂ) (v : Fin m → ZMod p) :
    ((conditionalChannel b U).map X * W v).trace =
      if ∀ i, v i ≠ 0 → b i = true then (X * W v).trace else 0 := by
  let D : ℂ := Fintype.card (Fin m → ZMod p)
  have each (y : Fin m → ZMod p) :
      ((U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ * W v).trace =
      ZMod.stdAddChar (∑ i, y i * v i) * (X * W v).trace := by
    calc
      _ = (X * ((U y : Matrix d d ℂ)ᴴ * W v) * (U y : Matrix d d ℂ)).trace := by
        rw [show (U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ * W v =
          (U y : Matrix d d ℂ) * (X * ((U y : Matrix d d ℂ)ᴴ * W v)) by simp [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]
      _ = _ := by rw [Matrix.mul_assoc, hconj]; simp
  simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map,
    Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, each,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  change (∑ y, (1 / D) * (ZMod.stdAddChar (∑ i, erase b y i * v i) * (X * W v).trace)) = _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.mul_sum, one_div, ← div_eq_inv_mul, maskedCharacter]
  split_ifs <;> simp

/-- The diagonal block for a reported mask equals its Bernoulli probability
times the output of the conditional Kraus channel. -/
theorem maskChannel_block (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (b : Fin m → Bool) (X : Matrix d d ℂ) (i j : d) :
    ((Flagged.maskChannel r hr₀ hr₁ U).map X) (b,i) (b,j) =
      (Tilt.maskMass r b : ℂ) * ((conditionalChannel b U).map X) i j := by
  classical
  let A (y : Fin m → ZMod p) := ((U y : Matrix d d ℂ) * X * (U y : Matrix d d ℂ)ᴴ) i j
  let g (b' : Fin m → Bool) (y : Fin m → ZMod p) : ℂ :=
    if b' = b then ((∏ k, ((if b' k then r else 1-r) / (p:ℝ))) : ℝ) * A (erase b' y) else 0
  let E := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => ZMod p)
  rw [Flagged.maskChannel, Flagged.independentChannel, Flagged.channel_entry, if_pos rfl]
  change (∑ x : Fin m → Bool × ZMod p, g (E x).1 (E x).2) = _
  rw [E.sum_comp (fun z => g z.1 z.2), Fintype.sum_prod_type]
  have fixed (a : Fin m → Bool) :
      (∑ y, g a y) = if a = b then
        ∑ y, ((∏ k, ((if a k then r else 1-r)/(p:ℝ))) : ℝ) * A (erase a y) else 0 := by
    by_cases h : a = b <;> simp [g, h]
  simp_rw [fixed]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_div_distrib]
  simp [Tilt.maskMass, A, div_eq_mul_inv, mul_assoc]

end Nonadditivity.MaskAction
