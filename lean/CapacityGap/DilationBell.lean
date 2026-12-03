import CapacityGap.Dilation
import CapacityGap.BellDraw
import CapacityGap.BellDecode
import CapacityGap.BellChartLaws
import Nonadditivity.HolevoTensorSuperadditivity

/-! Joint Bell encoding for the mask and multiplier channels. Conditional on the
public mask and multipliers the Bell-label error is uniform on a product set. -/

noncomputable section
namespace Nonadditivity.Dilation

open Finset Channels BellColumns BellTensor
open SubsetCapacity (prob prob_sum pairChannel)
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ
local notation "R" => Fin m → Fin h

private theorem sum_at_flags (b : M) (A : F) (f : M → G → F → R → ℂ) :
    (∑ k : (Fin m → Bool × ZMod p) × (F × R),
      if (Prod.fst ∘ k.1, k.2.1) = (b, A) then
        f (Prod.fst ∘ k.1) (Prod.snd ∘ k.1) k.2.1 k.2.2 else 0) =
      ∑ y, ∑ r, f b y A r := by
  let E := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => ZMod p)
  rw [Fintype.sum_prod_type, ← E.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ b', ∑ y, ∑ A', ∑ r, if (b', A') = (b, A) then f b' y A' r else 0) = _
  rw [sum_eq_single b]
  · apply sum_congr rfl
    intro y _
    rw [sum_eq_single A]
    · simp
    · intro A' _ hA; simp [hA]
    · simp
  · intro b' _ hb; simp [hb]
  · simp

private def groupedPair (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) :=
  ((Flagged.maskChannel l hl hl' U).tensor (partner hh U)).reindex
    (Equiv.refl _) (Equiv.prodProdProdComm M d F d)

private def jointDisplacement (U : G → unitary (Matrix d d ℂ)) (b : M) (A : F)
    (y : G) (r : R) : unitary (Matrix (d × d) (d × d) ℂ) :=
  tensorUnitary (U (MaskAction.erase b y)) (BellOutput.conjugateUnitary (U (word A r)))

private theorem grouped_entry (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) (X : Matrix (d × d) (d × d) ℂ)
    (b b' : M) (A A' : F) (i j : d × d) :
    ((groupedPair l hl hl' hh U).map X) ((b, A), i) ((b', A'), j) =
      if (b, A) = (b', A') then (BellReadout.maskMass l b * prob F A : ℝ) *
        ∑ y : G, ∑ r : R, (((p : ℝ)^m)⁻¹ * ((h : ℝ)^m)⁻¹ : ℝ) *
        (let V : Matrix (d × d) (d × d) ℂ := jointDisplacement U b A y r
         (V * X * Vᴴ) i j) else 0 := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  unfold groupedPair Flagged.maskChannel Flagged.independentChannel partner pairChannel
  rw [joint_map, Flagged.channel_entry]
  split_ifs
  · let f (b : M) (y : G) (A : F) (r : R) : ℂ :=
      ((∏ t, (if b t then l else 1-l) / (p : ℝ)) * prob (F × R) (A, r) : ℝ) *
        (let V : Matrix (d × d) (d × d) ℂ := jointDisplacement U b A y r
         (V * X * Vᴴ) i j)
    change (∑ k : (Fin m → Bool × ZMod p) × (F × R),
      if (Prod.fst ∘ k.1, k.2.1) = (b, A) then
        f (Prod.fst ∘ k.1) (Prod.snd ∘ k.1) k.2.1 k.2.2 else 0) = _
    rw [sum_at_flags, Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    dsimp only [f]
    rw [← mul_assoc]
    congr 1
    push_cast
    simp [BellReadout.maskMass, prob, Fintype.card_prod, Finset.prod_mul_distrib, div_eq_mul_inv]
    ring
  · rfl

/-- The same physical tensor channel, with its two public flags next to each
other and its two quantum output indices identified with the Bell alphabet. -/
def readoutChannel (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) (e : (d × d) ≃ G) :=
  (((Flagged.maskChannel l lo hi U).tensor (partner hh U)).reindex
    (Equiv.refl _) (Equiv.prodProdProdComm M d F d)).reindex
      (Equiv.refl _) ((Equiv.refl (M × F)).prodCongr e)

/-- On a retained coordinate the possible Bell errors are the negated
multiples of the reported multiplier. -/
def bellErrors (hhp : h ≤ p) (A : F) (i : Fin m) : Finset (ZMod p) :=
  (symbols hhp (A i)).map (Equiv.neg (ZMod p)).toEmbedding

/-- The joint probability of the two flags and a measured Bell label x₂
conditional on the transmitted label a. -/
def readoutLaw (hhp : h ≤ p) (l : ℝ) (a : G) (x : (M × F) × G) : ℝ :=
  BellReadout.maskMass l x.1.1 * prob F x.1.2 *
    Bell.uniformOn (BellReadout.noiseSupport (bellErrors hhp x.1.2) x.1.1) (x.2-a)

/-- All letters of the physical Bell code are diagonal in the same decoder
basis, with eigenvalues given by the flagged additive error law. -/
theorem bell_output_law (U : G → unitary (Matrix d d ℂ)) (W : G → Matrix d d ℂ)
    (hW : ∀ y, W y = (U y : Matrix d d ℂ)) (phase : G → G → ℂ)
    (mul : ∀ y z, W y * W z = phase y z • W (y + z))
    (unit : ∀ y z, Complex.normSq (phase y z) = 1) (adj : ∀ y, (W y)ᴴ = W (-y))
    (orth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0)
    (e : (d × d) ≃ G) (hh : 0 < h) (hhp : h ≤ p)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) (a : G) :
    let D : unitary (Matrix ((M × F) × G) ((M × F) × G) ℂ) := BellDecode.basis W orth e
    ((readoutChannel l hl hl' hh U e).output (input W orth a)).matrix =
      (D : Matrix _ _ ℂ) * Matrix.diagonal (fun x => (readoutLaw hhp l a x : ℂ)) *
        (star D : Matrix _ _ ℂ) := by
  dsimp only
  let S := groupedPair l hl hl' hh U
  let f := (Equiv.refl (M × F)).prodCongr e
  let T := S.reindex (Equiv.refl _) f
  change (T.output (input W orth a)).matrix = _
  have reindex : (T.output (input W orth a)).matrix =
      Matrix.reindex f f ((S.output (input W orth a)).matrix) :=
    KrausChannel.reindex_map S (Equiv.refl _) f _
  rw [reindex]
  ext ⟨⟨b, A⟩, x⟩ ⟨⟨b', A'⟩, y⟩ : 1
  rw [BellDecode.entry]
  change ((groupedPair l hl hl' hh U).map (projector W a)) ((b,A),e.symm x) ((b',A'),e.symm y) = _
  rw [grouped_entry]
  split_ifs
  · let P (w : G) := projector W w (e.symm x) (e.symm y)
    have shift (z : G) (r : R) :
        let V : Matrix (d × d) (d × d) ℂ := jointDisplacement U b A z r
        V * projector W a * Vᴴ = projector W (a + MaskAction.erase b z - word A r) := by
      have law := BellReadout.displaced_bell_projector W phase mul adj unit a
        (MaskAction.erase b z) (word A r) (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ)
      dsimp only at law
      simpa only [projector, amplitude, jointDisplacement, tensorUnitary, BellOutput.conjugateUnitary,
        hW] using law
    simp_rw [shift]
    have law := BellDraw.expectation hh b (fun i => symbols hhp (A i))
      (fun i => symbolEquiv hhp (A i)) a P
    change ((BellReadout.maskMass l b * prob F A : ℝ) : ℂ) * (∑ z : G, ∑ r : R,
        (((p : ℝ)^m)⁻¹ * ((h : ℝ)^m)⁻¹ : ℝ) *
          P (a + MaskAction.erase b z - BellDraw.draw (fun i => symbolEquiv hhp (A i)) r)) = _
    rw [law, Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [readoutLaw, Complex.ofReal_mul]
    ring_nf
    rfl
  · rfl

/-- Each public multiplier specifies a set of exactly \(h\) possible errors on
a retained coordinate. The displaced Bell ensemble achieves the associated
rate with an arbitrary orthogonal projective Weyl representation. -/
theorem bell_lower (U : G → unitary (Matrix d d ℂ)) (W : G → Matrix d d ℂ)
    (hW : ∀ y, W y = (U y : Matrix d d ℂ)) (phase : G → G → ℂ)
    (mul : ∀ y z, W y * W z = phase y z • W (y + z))
    (unit : ∀ y z, Complex.normSq (phase y z) = 1) (adj : ∀ y, (W y)ᴴ = W (-y))
    (orth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0)
    (e : (d × d) ≃ G) (hh : 0 < h) (hhp : h ≤ p)
    (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    (m : ℝ) * l * Real.log ((p : ℝ) / h) ≤
      ((Flagged.maskChannel l hl hl' U).tensor (partner hh U)).holevo := by
  let S := groupedPair l hl hl' hh U
  let f := (Equiv.refl (M × F)).prodCongr e
  have eq : (readoutChannel l hl hl' hh U e).holevo =
      ((Flagged.maskChannel l hl hl' U).tensor (partner hh U)).holevo :=
    (KrausChannel.holevo_reindex S (Equiv.refl _) f).trans (KrausChannel.holevo_reindex _ _ _)
  rw [← eq]
  exact BellReadout.manuscript_readout_bound _ (input W orth) (BellDecode.basis W orth e)
    l (prob F) (prob_sum _) (bellErrors hhp) hh (fun A i => by simp [bellErrors])
    (bell_output_law U W hW phase mul unit adj orth e hh hhp l hl hl')

/-- The lower bound concerns the same finite Kraus channels as the two
individual converses, with the multiplier vector as the whole dilation flag. -/
theorem bell_chart {p g h : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)
    (hh : 0 < h) (hhp : h ≤ p) (l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    ((2 * g^2 : ℕ) : ℝ) * l * Real.log ((p : ℝ) / h) ≤
      ((Flagged.maskChannel l hl hl' (ChartPresentation.unitaries A)).tensor
        (partner hh (ChartPresentation.unitaries A))).holevo := by
  obtain ⟨phase, mul, unit, adj, orth⟩ := BellChartLaws.laws A
  exact bell_lower _ _ (fun _ => rfl) phase mul unit adj orth (BellChartLaws.index A)
    hh hhp l hl hl'

end Nonadditivity.Dilation
