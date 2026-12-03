import CapacityGap.NonadditiveRealization

/-! The flagged Bell measurement for the actual mask and dilation
channels and its exact one-use classical mutual information in bits. -/

noncomputable section
namespace Nonadditivity.Dilation

open Entropy Channels Finset
open scoped Matrix Classical

/-- Born probability of an outcome in a specified orthonormal basis. -/
def basisProbability {O : Type*} [Fintype O] [DecidableEq O]
    (U : unitary (Matrix O O ℂ)) (ρ : DensityMatrix O) (o : O) : ℝ :=
  (((star U : Matrix O O ℂ) * ρ.matrix * (U : Matrix O O ℂ)) o o).re

/-- A state diagonal in the measurement basis has the indicated Born
probabilities for that very measurement. -/
theorem basisProbability_eq_of_diagonal {O : Type*} [Fintype O] [DecidableEq O]
    (D : unitary (Matrix O O ℂ)) (ρ : DensityMatrix O) (q : O → ℝ)
    (out : ρ.matrix = (D : Matrix O O ℂ) * Matrix.diagonal (fun x => (q x : ℂ)) * (star D : Matrix O O ℂ))
    (o : O) : basisProbability D ρ o = q o := by
  let U : Matrix O O ℂ := D
  have inv : star U * U = 1 := Unitary.coe_star_mul_self D
  have cancel (Y : Matrix O O ℂ) : star U * (U * Y * star U) * U = Y := by
    calc _ = ((star U * U) * Y) * (star U * U) := by simp only [Matrix.mul_assoc]
         _ = Y := by rw [inv, Matrix.one_mul, Matrix.mul_one]
  change ((star U * ρ.matrix * U) o o).re = _
  change ρ.matrix = U * _ * star U at out
  rw [out, cancel, Matrix.diagonal_apply_eq, Complex.ofReal_re]

/-- Shannon mutual information, in bits, of a uniform input and the outcome
of a classical readout with conditional probabilities `law`. -/
def uniformInformationBits {G O : Type*} [Fintype G] [Fintype O] (law : G → O → ℝ) : ℝ :=
  (shannon (fun o => ∑ a, (Fintype.card G : ℝ)⁻¹ * law a o) -
    ∑ a, (Fintype.card G : ℝ)⁻¹ * shannon (law a)) / Real.log 2

private theorem split_entropy {F G : Type*} [Fintype F] [Fintype G]
    (q : F → ℝ) (r : F → G → ℝ) (hr : ∀ f, ∑ y, r f y = 1) :
    shannon (fun x : F × G => q x.1 * r x.1 x.2) = shannon q + ∑ f, q f * shannon (r f) := by
  simp only [shannon, Fintype.sum_prod_type, mul_log_mul, sum_add_distrib,
    ← mul_sum, hr, mul_one, mul_neg, sum_neg_distrib, neg_add_rev]
  ac_rfl

private theorem additive_info {F G : Type*} [Fintype F] [Fintype G] [AddCommGroup G]
    (q : F → ℝ) (r : F → G → ℝ) (hq : ∑ f, q f = 1) (hr : ∀ f, ∑ y, r f y = 1) :
    uniformInformationBits (fun a (x : F × G) => q x.1 * r x.1 (x.2-a)) =
      (Real.log (Fintype.card G) - ∑ f, q f * shannon (r f)) / Real.log 2 := by
  let w : ℝ := (Fintype.card G : ℝ)⁻¹
  have count : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have norm : ∑ _ : G, w = 1 := by simp [w, count]
  have output (x : F × G) : (∑ a, w * (q x.1 * r x.1 (x.2-a))) = q x.1 * w := by
    simp_rw [mul_left_comm w (q x.1)]
    rw [← mul_sum, Bell.additiveUniformOutput _ (hr x.1)]
  have shift (a : G) (f : F) : ∑ y, r f (y-a) = 1 := by
    simpa only [sub_eq_add_neg] using (Equiv.sum_comp (Equiv.addRight (-a)) (r f)).trans (hr f)
  have conditional (a : G) : shannon (fun x : F × G => q x.1 * r x.1 (x.2-a)) =
      shannon q + ∑ f, q f * shannon (r f) := by
    rw [split_entropy q (fun f y => r f (y-a)) (shift a)]
    congr 1
    apply sum_congr rfl
    intro f _
    congr 1
    unfold shannon
    apply congrArg Neg.neg
    simpa only [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-a)) (fun y => r f y * Real.log (r f y))
  have uniform : shannon (fun _ : G => w) = Real.log (Fintype.card G) := by
    simp [shannon, w, Real.log_inv, count]
  change (shannon (fun x : F × G => ∑ a, w * (q x.1 * r x.1 (x.2-a))) -
    ∑ a, w * shannon (fun x : F × G => q x.1 * r x.1 (x.2-a))) / _ = _
  simp_rw [output, conditional]
  rw [split_entropy q (fun _ _ => w) (fun _ => norm)]
  simp_rw [uniform]
  rw [← sum_mul, hq, one_mul, ← sum_mul, norm, one_mul]
  ring

variable {p h m : ℕ} [Fact p.Prime]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ

/-- The exact classical information of the additive flagged law, in bits. -/
theorem readoutLaw_information (hh : 0 < h) (hhp : h ≤ p) (l : ℝ) :
    uniformInformationBits (readoutLaw (m := m) hhp l) = (m : ℝ) * l * Real.log ((p : ℝ)/h) / Real.log 2 := by
  let q (x : M × F) := BellReadout.maskMass l x.1 * SubsetCapacity.prob F x.2
  let r (x : M × F) := Bell.uniformOn (BellReadout.noiseSupport (bellErrors hhp x.2) x.1)
  have maskSum : ∑ b : M, BellReadout.maskMass l b = 1 := by
    unfold BellReadout.maskMass
    rw [← Fintype.prod_sum (fun (_ : Fin m) (bit : Bool) => if bit then l else 1-l)]
    simp
  have hq : ∑ x, q x = 1 := by simp only [q, Fintype.sum_prod_type, ← mul_sum, SubsetCapacity.prob_sum, mul_one, maskSum]
  have support (x : M × F) : (BellReadout.noiseSupport (bellErrors hhp x.2) x.1).Nonempty := by
    apply Fintype.piFinset_nonempty.mpr
    intro i
    split
    · apply card_pos.mp
      simpa [bellErrors] using hh
    · exact univ_nonempty
  have hr (x) : ∑ y, r x y = 1 := Bell.uniform_sums_one _ (support x)
  change uniformInformationBits (fun a (x : (M × F) × G) => q x.1 * r x.1 (x.2-a)) = _
  rw [additive_info q r hq hr]
  congr 1
  have cardG : (Fintype.card G : ℝ) = (p : ℝ)^m := by simp
  rw [cardG]
  calc
    _ = ∑ x : M × F, q x * (Real.log ((p : ℝ)^m) - shannon (r x)) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul]
    _ = ∑ A : F, SubsetCapacity.prob F A * ∑ b : M, BellReadout.maskMass l b *
        (Real.log ((p : ℝ)^m) - shannon (r (b,A))) := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [q, mul_sum, mul_left_comm, mul_assoc]
    _ = _ := by
      have each (A : F) : (∑ b : M, BellReadout.maskMass l b *
          (Real.log ((p : ℝ)^m) - shannon (r (b,A)))) = (m : ℝ)*l*Real.log ((p : ℝ)/h) := by
        have H (b : M) : shannon (r (b,A)) = Real.log ((BellReadout.noiseSupport (bellErrors hhp A) b).card : ℝ) :=
          Bell.entropy_uniform _ (support (b,A))
        simp_rw [H]
        exact Bell.flaggedRate hh l (bellErrors hhp A) (fun i => by simp [bellErrors])
      simp_rw [each]
      rw [← sum_mul, SubsetCapacity.prob_sum, one_mul]

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (X : CoreTensor.Representation B d)

/-- For every nondegenerate alternating form and physical Weyl representation,
one use of each actual channel and one fixed Bell measurement give exactly
the stated classical mutual information for the uniform Bell code. -/
theorem representation_readout (two : (2 : ZMod p) ≠ 0)
    (hd : Fintype.card G = Fintype.card d * Fintype.card d)
    (hh : 0 < h) (hhp : h ≤ p) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let U := DualMask.displacement B ha hn X
    let W := fun y : G => (U y : Matrix d d ℂ)
    let e := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
    let orth := displacement_orthogonal B ha hn X
    let T := readoutChannel l lo hi hh U e
    let law := fun a o => basisProbability (BellDecode.basis W orth e) (T.output (BellColumns.input W orth a)) o
    (∀ a o, law a o = readoutLaw hhp l a o) ∧
      uniformInformationBits law = (m : ℝ)*l*Real.log ((p : ℝ)/h)/Real.log 2 := by
  let U := DualMask.displacement B ha hn X
  let W := fun y : G => (U y : Matrix d d ℂ)
  let e := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
  let orth := displacement_orthogonal B ha hn X
  let T := readoutChannel l lo hi hh U e
  let D : unitary (Matrix ((M × F) × G) ((M × F) × G) ℂ) := BellDecode.basis W orth e
  let law := fun a o => basisProbability D (T.output (BellColumns.input W orth a)) o
  change (∀ a o, law a o = _) ∧ uniformInformationBits law = _
  choose phase unit mul using (SprinklingChart.system B ha hn two X hd).mul
  have adj (a : G) : (W a)ᴴ = W (-a) := by
    change (X.W (-DualMask.dual B hn a))ᴴ = X.W (-DualMask.dual B hn (-a))
    rw [← X.adjoint, map_neg]
  have born (a o) : law a o = readoutLaw hhp l a o := by
    exact basisProbability_eq_of_diagonal D _ (readoutLaw hhp l a)
      (bell_output_law U W (fun _ => rfl) phase mul unit adj orth e hh hhp l lo hi a) o
  refine ⟨born, ?_⟩
  rw [show law = readoutLaw hhp l from funext (fun a => funext (born a))]
  exact readoutLaw_information hh hhp l

end Nonadditivity.Dilation
