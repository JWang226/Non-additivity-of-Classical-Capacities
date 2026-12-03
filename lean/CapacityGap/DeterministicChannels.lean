import CapacityGap.DeterministicCatalogue
import CapacityGap.DeterministicExceptionalRates
import CapacityGap.NonadditiveRealization
import CapacityGap.NonadditiveSeparation

/-! Ordered products of mask and dilation channels for even catalogue blocks.
The same chosen Weyl realization is used for both members of each pair. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Channels Operational

/-- An even block, including its deterministic commutation matrix. -/
structure WeylBlock (p : ℕ) [Fact p.Prime] where
  half : ℕ
  form : Form (ZMod p) (2 * half)

variable {p : ℕ} [Fact p.Prime]

namespace WeylBlock

abbrev size (a : WeylBlock p) := 2 * a.half
abbrev bilinear (a : WeylBlock p) := (ChartCore.matrix (upper p a.form)).toBilin'

theorem nondegenerate (a : WeylBlock p) : a.bilinear.Nondegenerate := by
  apply Matrix.nondegenerate_toBilin'_iff.mpr
  exact Matrix.nondegenerate_of_det_ne_zero (by simpa using a.form.property.2)

def weyl (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  Classical.choice (Dilation.finite_representation (upper p a.form) two a.nondegenerate.ker_eq_bot)

abbrev unitaryFamily (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  DualMask.displacement a.bilinear (ChartCore.matrix_isAlt _ two) a.nondegenerate (a.weyl two)

/-- The chosen Weyl table and its dual-labeled physical displacements. -/
def system (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :
    PhysicalSprinkling.System p a.size (Fin (p ^ (a.size / 2))) :=
  SprinklingChart.system a.bilinear (ChartCore.matrix_isAlt _ two) a.nondegenerate two
    (a.weyl two) (Dilation.word_card p a.size ⟨a.half, by simp [size, two_mul]⟩)

/-- These two physical channels share the realization of exactly the listed block. -/
def mask (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :=
  FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi (a.unitaryFamily two))

def dilation (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :=
  FiniteQuantumChannel.ofKraus (Dilation.partner
    (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) (a.unitaryFamily two))

theorem block_bell (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ)
    (lo : 0 ≤ l) (hi : l ≤ 1) :
    (a.size : ℝ) * (l * QIT.log2 ((p : ℝ) / Nat.sqrt p)) ≤
      (tensorChannel (a.mask two l lo hi) (a.dilation two)).chi := by
  change _ ≤ _ / Real.log 2
  apply (le_div_iff₀ (Real.log_pos one_lt_two)).2
  have h := Dilation.representation_bell a.bilinear (ChartCore.matrix_isAlt _ two)
    a.nondegenerate two (a.weyl two) (Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size, two_mul]⟩)
    (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) l lo hi
  exact le_trans (by simp [QIT.log2, mul_assoc, (Real.log_pos one_lt_two).ne']) h

theorem block_dimensions (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ)
    (lo : 0 ≤ l) (hi : l ≤ 1) :
    let P := a.mask two l lo hi
    let Q := a.dilation two
    Fintype.card (P.Input × Q.Input) = p ^ a.size ∧
      Fintype.card (P.Output × Q.Output) = (2 * p * (p - 1)) ^ a.size :=
  Dilation.register_dimensions p a.size ⟨a.half, by simp [WeylBlock.size, two_mul]⟩

end WeylBlock

/-- Tensor product in list order; the empty product is the one-dimensional channel. -/
def channelProduct : List FiniteQuantumChannel → FiniteQuantumChannel
  | [] => FiniteQuantumChannel.ofKraus (KrausChannel.identity (ι := Unit))
  | P :: tail => tensorChannel P (channelProduct tail)

/-- Regrouping the four factors sends every codeword through the same Kraus
map up to input and output basis permutations. -/
theorem chi_tensor_shuffle (A B C D : FiniteQuantumChannel) :
    (tensorChannel (tensorChannel A B) (tensorChannel C D)).chi =
      (tensorChannel (tensorChannel A C) (tensorChannel B D)).chi := by
  let T := (A.channel.tensor B.channel).tensor (C.channel.tensor D.channel)
  let S := (A.channel.tensor C.channel).tensor (B.channel.tensor D.channel)
  let ei := Equiv.prodProdProdComm A.Input B.Input C.Input D.Input
  let eo := Equiv.prodProdProdComm A.Output B.Output C.Output D.Output
  change T.holevoBits = S.holevoBits
  rw [← KrausChannel.holevoBits_reindex T ei eo]
  apply KrausChannel.holevoBits_eq_of_map_eq
  intro X
  obtain ⟨Y, rfl⟩ := (Matrix.reindex ei ei).surjective X
  rw [KrausChannel.reindex_map]
  exact (KrausChannel.tensor_shuffle_map A.channel B.channel C.channel D.channel Y).symm

/-- Mask and dilation channels for an ordered list of possibly different
catalogue forms. Repeated forms and the symplectic padding are ordinary factors. -/
def maskProduct (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :=
  channelProduct (xs.map (fun a => a.mask two l lo hi))

def dilationProduct (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0) :=
  channelProduct (xs.map (fun a => a.dilation two))

theorem product_bell (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    ((xs.map WeylBlock.size).sum : ℝ) * (l * QIT.log2 ((p : ℝ) / Nat.sqrt p)) ≤
      (tensorChannel (maskProduct xs two l lo hi) (dilationProduct xs two)).chi := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, zero_mul]
    exact FiniteQuantumChannel.chi_nonneg _
  | cons x xs ih =>
    let A := x.mask two l lo hi
    let B := maskProduct xs two l lo hi
    let C := x.dilation two
    let D := dilationProduct xs two
    change _ ≤ (tensorChannel (tensorChannel A B) (tensorChannel C D)).chi
    rw [chi_tensor_shuffle A B C D]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact (add_le_add (x.block_bell two l lo hi) ih).trans
      ((A.channel.tensor C.channel).holevoBits_tensor_superadditive (B.channel.tensor D.channel))

theorem product_dimensions (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let P := maskProduct xs two l lo hi
    let Q := dilationProduct xs two
    Fintype.card (P.Input × Q.Input) = p ^ (xs.map WeylBlock.size).sum ∧
      Fintype.card (P.Output × Q.Output) = (2 * p * (p - 1)) ^ (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil =>
    change Fintype.card (Unit × Unit) = p ^ 0 ∧ Fintype.card (Unit × Unit) = _ ^ 0
    rw [pow_zero, pow_zero]
    decide
  | cons x xs ih =>
    obtain ⟨hi₁, ho₁⟩ := x.block_dimensions two l lo hi
    obtain ⟨hi₂, ho₂⟩ := ih
    let A := x.mask two l lo hi
    let B := maskProduct xs two l lo hi
    let C := x.dilation two
    let D := dilationProduct xs two
    change Fintype.card ((A.Input × B.Input) × (C.Input × D.Input)) = _ ∧
      Fintype.card ((A.Output × B.Output) × (C.Output × D.Output)) = _
    simp only [List.map_cons, List.sum_cons, pow_add]
    constructor
    · rw [Fintype.card_congr (Equiv.prodProdProdComm A.Input B.Input C.Input D.Input),
        Fintype.card_prod, hi₁, hi₂]
    · rw [Fintype.card_congr (Equiv.prodProdProdComm A.Output B.Output C.Output D.Output),
        Fintype.card_prod, ho₁, ho₂]

end Nonadditivity.DeterministicCatalogue
