import CapacityGap.MaskAction
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! Domination of adjacent physical masked-channel outputs. -/
noncomputable section
namespace Nonadditivity.MaskAffinity
open Channels Entropy MaskAction
open scoped MatrixOrder Matrix ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ

/-- Retaining one extra mask coordinate multiplies the output by at most the
alphabet size in Loewner order. The removed coordinate's zero displacement
gives precisely the more-retained state inside the old Kraus average. -/
theorem adjacent_domination (U : (Fin m → ZMod p) → unitary (Mat d))
    (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    ((conditionalChannel (Function.update b i true) U).output ρ).matrix ≤
      (p:ℝ) • ((conditionalChannel b U).output ρ).matrix := by
  classical
  let S := Equiv.funSplitAt i (ZMod p)
  let A (y : Fin m → ZMod p) := (U y : Mat d) * ρ.matrix * (U y : Mat d)ᴴ
  let c : ℝ := 1/Fintype.card (Fin m → ZMod p)
  have hA (y : Fin m → ZMod p) : 0 ≤ c • A y := smul_nonneg (by dsimp [c]; positivity)
    (ρ.positive.mul_mul_conjTranspose_same _).nonneg
  have havg (b' : Fin m → Bool) : ((conditionalChannel b' U).output ρ).matrix =
      ∑ y, c • A (erase b' y) := by
    change (conditionalChannel b' U).map ρ.matrix = _
    simp only [conditionalChannel, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    apply Finset.sum_congr rfl
    intro y _
    ext u v : 1
    simp [c, A, Complex.real_smul, smul_eq_mul]
  have heq (k : ZMod p) (z : {j // j ≠ i} → ZMod p) :
      erase (Function.update b i true) (S.symm (k,z)) = erase b (S.symm (0,z)) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [erase, S, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [erase, S, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  let f (k : ZMod p) (z : {j // j ≠ i} → ZMod p) := c • A (erase b (S.symm (k,z)))
  have hsingle (z : {j // j ≠ i} → ZMod p) : f 0 z ≤ ∑ k, f k z :=
    Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => hA _) (Finset.mem_univ 0)
  rw [havg, havg, ← S.symm.sum_comp (fun y => c • A (erase (Function.update b i true) y)),
    ← S.symm.sum_comp (fun y => c • A (erase b y)), Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [heq]
  change (∑ _ : ZMod p, ∑ z, f 0 z) ≤ (p : ℝ) • ∑ k, ∑ z, f k z
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℝ p,
    Finset.sum_comm (f := fun k z => f k z)]
  exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum (fun z _ => hsingle z)) (Nat.cast_nonneg _)

end Nonadditivity.MaskAffinity
