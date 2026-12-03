import CapacityGap.DeterministicSeparation
import CapacityGap.NonadditiveEntropy

/-! The one-use minimum-output-entropy loss for the ordered catalogue pair,
including its full classical flags, equals its one-use Holevo gain. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open ActualConsequences Channels Operational NonadditiveEntropy
open scoped Matrix ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

/-- Keep the covariance action and its error labels together when multiplying
channels with different block sizes. -/
private structure Covariance (T : FiniteQuantumChannel) where
  Label : Type
  [finite : Fintype Label]
  [dec : DecidableEq Label]
  [inh : Nonempty Label]
  basis : ErrorBasis T.Input Label
  action : Label → unitary (Matrix T.Output T.Output ℂ)
  cov : Covariant T.channel basis action

attribute [local instance] Covariance.finite Covariance.dec Covariance.inh

private def blockBasis (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :
    ErrorBasis (Fin (p^(a.size/2))) (Fin a.size → ZMod p) where
  U := a.unitaryFamily two
  index := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod]
    exact (Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size, two_mul]⟩).symm)
  orth y z := by
    let e := DualMask.dual a.bilinear a.nondegenerate
    have h := (a.system two).orth (-e y) (-e z)
    change _ = if _ then _ else _ at h
    simpa only [neg_inj, EmbeddingLike.apply_eq_iff_eq] using h

private theorem block_commutes (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :
    CommutesUpToPhase (blockBasis a two) := by
  intro x y
  obtain ⟨c, hc, hxy⟩ := (a.system two).mul x y
  obtain ⟨f, hf, hyx⟩ := (a.system two).mul y x
  refine ⟨c * conj f, by simp [Complex.normSq_mul, hc, hf], ?_⟩
  let U (i : Fin a.size → ZMod p) : Matrix (Fin (p^(a.size/2))) (Fin (p^(a.size/2))) ℂ :=
    (a.system two).U i
  change U x * U y = (c * conj f) • (U y * U x)
  change U x * U y = c • U (x+y) at hxy
  change U y * U x = f • U (y+x) at hyx
  have cancel : conj f * f = 1 := by rw [mul_comm, Complex.mul_conj, hf]; norm_num
  rw [hxy, hyx, add_comm y x, smul_smul, mul_assoc, cancel, mul_one]

private def maskCovariance (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) : Covariance (a.mask two l lo hi) where
  Label := Fin a.size → ZMod p
  basis := blockBasis a two
  action := flaggedAction (Fin a.size → Bool) (blockBasis a two)
  cov := by apply flagged_covariant (blockBasis a two) (block_commutes a two)

private def dilationCovariance (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) :
    Covariance (a.dilation two) where
  Label := Fin a.size → ZMod p
  basis := (blockBasis a two).conjugate
  action := flaggedAction (Fin a.size → (ZMod p)ˣ) (blockBasis a two).conjugate
  cov := by apply flagged_covariant (blockBasis a two).conjugate (block_commutes a two).conjugate

private def unitBasis : ErrorBasis Unit Unit where
  U := fun _ => 1
  index := Equiv.prodPUnit Unit
  orth := by rintro ⟨⟩ ⟨⟩; simp

private theorem unitCovariant :
    Covariant (KrausChannel.identity (ι := Unit)) unitBasis
      (fun _ => (1 : unitary (Matrix Unit Unit ℂ))) := by
  intro _ _
  refine ⟨1, by simp, ?_⟩
  simp [KrausChannel.identity, unitBasis]

private def productCovariance {α : Type} (f : α → FiniteQuantumChannel)
    (C : ∀ a, Covariance (f a)) : (xs : List α) → Covariance (channelProduct (xs.map f))
  | [] =>
    { Label := Unit, basis := unitBasis, action := fun _ => 1,
      cov := unitCovariant }
  | a :: tail =>
    let L := C a
    let R := productCovariance f C tail
    { Label := L.Label × R.Label, basis := L.basis.tensor R.basis,
      action := fun i => BellTensor.tensorUnitary (L.action i.1) (R.action i.2),
      cov := L.cov.tensor R.cov }

/-- Equality of the two one-use additivity gaps for every ordered block list.
Exceptional blocks and the padding require no estimates. -/
theorem product_entropy_gap (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let P := maskProduct xs two l lo hi
    let Q := dilationProduct xs two
    let J := tensorChannel P Q
    J.chi - P.chi - Q.chi = minimumEntropyBits P.channel + minimumEntropyBits Q.channel -
      minimumEntropyBits J.channel := by
  intro P Q J
  let A := productCovariance _ (fun a : WeylBlock p => maskCovariance a two l lo hi) xs
  let B := productCovariance _ (fun a : WeylBlock p => dilationCovariance a two) xs
  exact minimumEntropy_gap A.cov B.cov

/-- The explicit scheduled pair has all three additivity gaps in bits, with the
same dimension-dependent lower bound. -/
theorem explicit_three_gaps (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : thresholdSize p ≤ 2*H) :
    let q := Classical.choice (QualitativeParameters.bounds p big)
    let two : (2 : ZMod p) ≠ 0 := NonadditiveForm.two_ne_zero (by linarith only [big])
    let xs := orderedBlocks p H
    let P := maskProduct xs two q.l (by linarith only [q.retention_lo])
      (by linarith only [q.retention_hi])
    let Q := dilationProduct xs two
    let m : ℝ := (2*H : ℕ)
    let J := tensorChannel P Q
    let loss := minimumEntropyBits P.channel + minimumEntropyBits Q.channel -
      minimumEntropyBits J.channel
    let gap := m/(4*(p : ℝ)^128)
    J.chi - P.chi - Q.chi = loss ∧
      gap ≤ J.regularizedHolevo - P.regularizedHolevo - Q.regularizedHolevo ∧
      gap ≤ J.chi - P.chi - Q.chi ∧ gap ≤ loss := by
  intro q two xs P Q m J loss gap
  have h := (explicit_all_blocklengths p H big size).2.2
  have margin : P.regularizedHolevo + Q.regularizedHolevo + gap ≤ J.chi := h.1.trans h.2
  have eq : J.chi - P.chi - Q.chi = loss := product_entropy_gap xs two q.l _ _
  have hol : gap ≤ J.chi - P.chi - Q.chi := by
    linarith only [margin, P.chi_le_regularizedHolevo, Q.chi_le_regularizedHolevo]
  exact ⟨eq, by linarith only [margin, J.chi_le_regularizedHolevo], hol, hol.trans eq.le⟩

end Nonadditivity.DeterministicCatalogue
