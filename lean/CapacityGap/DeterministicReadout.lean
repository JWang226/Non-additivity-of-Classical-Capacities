import CapacityGap.DeterministicCatalogueChannels
import CapacityGap.NonadditiveReadout

/-! The product Bell encoding and orthonormal readout for the scheduled channels.
All probabilities are Born probabilities of their actual tensor Kraus map. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Operational Channels Entropy Dilation
open scoped Classical Matrix Kronecker ComplexOrder
set_option maxHeartbeats 1600000

/-- One uniformly chosen finite message, a normalized signal, and one fixed
orthonormal measurement of the channel output. The equivalence only labels outcomes. -/
structure BasisReadout (T : FiniteQuantumChannel) where
  Message : Type
  messageFinite : Fintype Message
  messageNonempty : Nonempty Message
  Outcome : Type
  outcomeFinite : Fintype Outcome
  outcomeDecidable : DecidableEq Outcome
  code : Message → DensityMatrix T.Input
  labels : T.Output ≃ Outcome
  decoder : unitary (Matrix Outcome Outcome ℂ)

attribute [instance] BasisReadout.messageFinite BasisReadout.messageNonempty
  BasisReadout.outcomeFinite BasisReadout.outcomeDecidable

namespace BasisReadout

def law {T : FiniteQuantumChannel} (s : BasisReadout T) (a : s.Message) (o : s.Outcome) : ℝ :=
  basisProbability s.decoder ((T.channel.output (s.code a)).reindex s.labels) o

def information {T : FiniteQuantumChannel} (s : BasisReadout T) := uniformInformationBits s.law

theorem law_sum {T : FiniteQuantumChannel} (s : BasisReadout T) (a : s.Message) :
    ∑ o, s.law a o = 1 := by
  let ρ := (T.channel.output (s.code a)).reindex s.labels
  let σ := ρ.unitaryConjugate (star s.decoder)
  have eq (o : s.Outcome) : s.law a o = (σ.matrix o o).re := by
    simp [law, basisProbability, σ, ρ, DensityMatrix.unitaryConjugate]
  simp_rw [eq]
  rw [← Complex.re_sum]
  exact congrArg Complex.re σ.normalized

private theorem basis_tensor {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : unitary (Matrix A A ℂ)) (V : unitary (Matrix B B ℂ))
    (ρ : DensityMatrix A) (σ : DensityMatrix B) (a : A) (b : B) :
    basisProbability (BellTensor.tensorUnitary U V) (ρ.tensor σ) (a,b) =
      basisProbability U ρ a * basisProbability V σ b := by
  let R := ρ.unitaryConjugate (star U)
  have realEntry : (R.matrix a a).im = 0 := Complex.conj_eq_iff_im.mp (R.positive.isHermitian.apply a a)
  change (((((U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ))ᴴ * (ρ.matrix ⊗ₖ σ.matrix)) *
    ((U : Matrix A A ℂ) ⊗ₖ (V : Matrix B B ℂ))) (a,b) (a,b)).re = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.kroneckerMap_apply, Complex.mul_re]
  have eq : R.matrix = (U : Matrix A A ℂ)ᴴ * ρ.matrix * (U : Matrix A A ℂ) := by
    simp [R, DensityMatrix.unitaryConjugate, Matrix.star_eq_conjTranspose]
  rw [eq] at realEntry
  simp only [realEntry, zero_mul, sub_zero]
  rfl

def tensor {T S : FiniteQuantumChannel} (c : BasisReadout T) (e : BasisReadout S) :
    BasisReadout (tensorChannel T S) where
  Message := c.Message × e.Message
  messageFinite := inferInstance
  messageNonempty := inferInstance
  Outcome := c.Outcome × e.Outcome
  outcomeFinite := inferInstance
  outcomeDecidable := inferInstance
  code a := (c.code a.1).tensor (e.code a.2)
  labels := c.labels.prodCongr e.labels
  decoder := BellTensor.tensorUnitary c.decoder e.decoder

theorem tensor_law {T S : FiniteQuantumChannel} (c : BasisReadout T) (e : BasisReadout S)
    (a : c.Message × e.Message) (o : c.Outcome × e.Outcome) :
    (c.tensor e).law a o = c.law a.1 o.1 * e.law a.2 o.2 := by
  change basisProbability _ (((T.channel.tensor S.channel).output ((c.code a.1).tensor (e.code a.2))).reindex _) _ = _
  rw [KrausChannel.tensor_output]
  exact basis_tensor c.decoder e.decoder ((T.channel.output (c.code a.1)).reindex c.labels)
    ((S.channel.output (e.code a.2)).reindex e.labels) o.1 o.2

private theorem info_product {I J O P : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype O] [Fintype P] (f : I → O → ℝ) (g : J → P → ℝ)
    (hf : ∀ i, ∑ o, f i o = 1) (hg : ∀ j, ∑ o, g j o = 1) :
    uniformInformationBits (fun (ij : I × J) (op : O × P) => f ij.1 op.1 * g ij.2 op.2) =
      uniformInformationBits f + uniformInformationBits g := by
  let w : ℝ := (Fintype.card I : ℝ)⁻¹
  let v : ℝ := (Fintype.card J : ℝ)⁻¹
  have sw : (∑ _ : I, w) = 1 := by simp [w, Fintype.card_ne_zero]
  have sv : (∑ _ : J, v) = 1 := by simp [v, Fintype.card_ne_zero]
  let q := fun o => ∑ i, w * f i o
  let r := fun z => ∑ j, v * g j z
  have hq : ∑ o, q o = 1 := by
    simp only [q]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hf, mul_one, sw]
  have hr : ∑ z, r z = 1 := by
    simp only [r]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hg, mul_one, sv]
  have pairw : (Fintype.card (I×J) : ℝ)⁻¹ = w*v := by
    simp [w, v, Fintype.card_prod, mul_comm]
  have sep (A : I → ℝ) (B : J → ℝ) :
      (∑ ij : I × J, A ij.1 * B ij.2) = (∑ i, A i) * ∑ j, B j := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have avg (o : O × P) : (∑ ij : I × J, w*v*(f ij.1 o.1*g ij.2 o.2)) = q o.1*r o.2 := by
    dsimp only [q,r]
    rw [← sep]
    exact Finset.sum_congr rfl (fun ij _ => by ring)
  have cond : (∑ ij : I × J, w*v*(shannon (f ij.1) + shannon (g ij.2))) =
      (∑ i, w*shannon (f i)) + ∑ j, v*shannon (g j) := by
    have terms (i j) : w*v*(shannon (f i)+shannon (g j)) =
        (w*shannon (f i))*v + w*(v*shannon (g j)) := by ring
    simp_rw [terms]
    rw [Finset.sum_add_distrib, sep (fun i => w*shannon (f i)) (fun _ => v),
      sep (fun _ => w) (fun j => v*shannon (g j)), sv, sw, mul_one, one_mul]
  unfold uniformInformationBits
  rw [pairw]
  simp_rw [avg, fun ij : I × J => shannon_product (f ij.1) (g ij.2) (hf _) (hg _)]
  rw [shannon_product q r hq hr, cond]
  dsimp [q,r,w,v]
  ring

theorem tensor_information {T S : FiniteQuantumChannel} (c : BasisReadout T) (e : BasisReadout S) :
    (c.tensor e).information = c.information + e.information := by
  change uniformInformationBits _ = _
  rw [show (c.tensor e).law = (fun a o => c.law a.1 o.1 * e.law a.2 o.2) from
    funext (fun a => funext (c.tensor_law e a))]
  exact info_product _ _ c.law_sum e.law_sum

/-- Transfer a fixed encoding and measurement across basis permutations of the
channel. The classical labels and all its Born probabilities are preserved. -/
def pull {T S : FiniteQuantumChannel} (e : Relabel T S) (s : BasisReadout S) : BasisReadout T where
  Message := s.Message
  messageFinite := inferInstance
  messageNonempty := inferInstance
  Outcome := s.Outcome
  outcomeFinite := inferInstance
  outcomeDecidable := inferInstance
  code a := (s.code a).reindex e.i.symm
  labels := e.o.trans s.labels
  decoder := s.decoder

theorem pull_law {T S : FiniteQuantumChannel} (e : Relabel T S) (s : BasisReadout S)
    (a : s.Message) (o : s.Outcome) : (pull e s).law a o = s.law a o := by
  let ρ := (s.code a).reindex e.i.symm
  have map (X : Matrix S.Input S.Input ℂ) :
      S.channel.map X = (T.channel.reindex e.i e.o).map X := by
    apply KrausChannel.map_eq_of_kraus_equiv _ _ e.k
    intro u
    ext i j
    exact (e.entries (e.k.symm u) (e.o.symm i) (e.i.symm j) |>.trans (by simp)).symm
  have eq : Matrix.reindex e.i e.i ρ.matrix = (s.code a).matrix := by
    ext x y
    simp [ρ, DensityMatrix.reindex, Matrix.reindex_apply]
  have state : (T.channel.output ρ).reindex e.o = S.channel.output (s.code a) := by
    apply DensityMatrix.ext
    change Matrix.reindex e.o e.o (T.channel.map ρ.matrix) = S.channel.map (s.code a).matrix
    rw [← KrausChannel.reindex_map T.channel e.i e.o, eq, map]
  have seq : ((T.channel.output ρ).reindex (e.o.trans s.labels)) =
      (S.channel.output (s.code a)).reindex s.labels := by
    rw [← state]
    apply DensityMatrix.ext
    rfl
  exact congrArg (fun z : DensityMatrix s.Outcome => basisProbability s.decoder z o) seq

theorem pull_information {T S : FiniteQuantumChannel} (e : Relabel T S) (s : BasisReadout S) :
    (pull e s).information = s.information :=
  congrArg uniformInformationBits (funext (fun a => funext (pull_law e s a)))

end BasisReadout

private def fourShuffle (A B C D : FiniteQuantumChannel) :
    Relabel (tensorChannel (tensorChannel A B) (tensorChannel C D))
      (tensorChannel (tensorChannel A C) (tensorChannel B D)) :=
  ⟨Equiv.prodProdProdComm _ _ _ _, Equiv.prodProdProdComm _ _ _ _, Equiv.prodProdProdComm _ _ _ _,
    fun _ _ _ => mul_mul_mul_comm _ _ _ _⟩

variable {p : ℕ} [Fact p.Prime]

private def makeLocal {m : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (X : CoreTensor.Representation B d)
    (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let U := DualMask.displacement B ha hn X
    BasisReadout (tensorChannel (FiniteQuantumChannel.ofKraus (Flagged.maskChannel l lo hi U))
      (FiniteQuantumChannel.ofKraus (Dilation.partner (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) U))) := by
  let U := DualMask.displacement B ha hn X
  let W := fun y : Fin m → ZMod p => (U y : Matrix d d ℂ)
  let e := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
  let orth := displacement_orthogonal B ha hn X
  let D : unitary (Matrix (((Fin m → Bool) × (Fin m → (ZMod p)ˣ)) × (Fin m → ZMod p)) _ ℂ) :=
    BellDecode.basis W orth e
  let inputs : (Fin m → ZMod p) → DensityMatrix (d×d) := BellColumns.input W orth
  exact { Message := Fin m → ZMod p, messageFinite := inferInstance, messageNonempty := inferInstance,
          Outcome := ((Fin m → Bool) × (Fin m → (ZMod p)ˣ)) × (Fin m → ZMod p),
          outcomeFinite := inferInstance, outcomeDecidable := inferInstance,
          code := inputs,
          labels := (Equiv.prodProdProdComm _ _ _ _).trans ((Equiv.refl _).prodCongr e),
          decoder := D }


private theorem local_information {m : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (X : CoreTensor.Representation B d)
    (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)
    (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    (makeLocal B ha hn X hd l lo hi).information = (m:ℝ) * (l * QIT.log2 ((p:ℝ)/Nat.sqrt p)) := by
  let U := DualMask.displacement B ha hn X
  let W := fun y : Fin m → ZMod p => (U y : Matrix d d ℂ)
  let e := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
  let orth := displacement_orthogonal B ha hn X
  let D : unitary (Matrix (((Fin m → Bool) × (Fin m → (ZMod p)ˣ)) × (Fin m → ZMod p)) _ ℂ) :=
    BellDecode.basis W orth e
  let hpos := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  let P := Flagged.maskChannel l lo hi U
  let Q := Dilation.partner hpos U
  let e₁ := Equiv.prodProdProdComm (Fin m → Bool) d (Fin m → (ZMod p)ˣ) d
  let e₂ := (Equiv.refl ((Fin m → Bool) × (Fin m → (ZMod p)ˣ))).prodCongr e
  have same (ρ : DensityMatrix (d×d)) :
      ((P.tensor Q).output ρ).reindex (e₁.trans e₂) = (Dilation.readoutChannel l lo hi hpos U e).output ρ := by
    apply DensityMatrix.ext
    have h₁ := KrausChannel.reindex_map (P.tensor Q) (Equiv.refl _) e₁ ρ.matrix
    have h₂ := KrausChannel.reindex_map ((P.tensor Q).reindex (Equiv.refl _) e₁) (Equiv.refl _) e₂ ρ.matrix
    simp only [Matrix.reindex_refl_refl] at h₁ h₂
    exact (congrArg (Matrix.reindex e₂ e₂) h₁.symm).trans h₂.symm
  have h := (Dilation.representation_readout B ha hn X two hd hpos (Nat.sqrt_le_self p) l lo hi).2
  change uniformInformationBits (fun v o => basisProbability D
    (((P.tensor Q).output (BellColumns.input W orth v)).reindex (e₁.trans e₂)) o) = _
  simp_rw [same]
  exact h.trans (by unfold QIT.log2; ring)

/-- The local code uses the Bell basis of the block's dual displacements, measured
with its matching Bell decoder after reading both classical flags. -/
def blockReadout (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    BasisReadout (tensorChannel (a.mask two l lo hi) (a.dilation two)) :=
  makeLocal a.bilinear (ChartCore.matrix_isAlt _ two) a.nondegenerate (a.weyl two)
    (Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size,two_mul]⟩) l lo hi

theorem blockReadout_information (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    (blockReadout a two l lo hi).information = (a.size : ℝ) * (l * QIT.log2 ((p:ℝ)/Nat.sqrt p)) :=
  local_information a.bilinear (ChartCore.matrix_isAlt _ two) a.nondegenerate (a.weyl two)
    (Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size,two_mul]⟩) two l lo hi

/-- An ordered product of these physical Bell readouts, regrouped to put all
mask-channel inputs on one side of the pair and all dilation inputs on the other. -/
def orderedReadout (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    (xs : List (WeylBlock p)) →
    BasisReadout (tensorChannel (maskProduct xs two l lo hi) (dilationProduct xs two))
  | [] => { Message := Unit, messageFinite := inferInstance, messageNonempty := inferInstance,
            Outcome := Unit × Unit, outcomeFinite := inferInstance, outcomeDecidable := inferInstance,
            code := fun _ => maximallyMixed _, labels := Equiv.refl _, decoder := 1 }
  | a :: xs => BasisReadout.pull
      (fourShuffle (a.mask two l lo hi) (maskProduct xs two l lo hi) (a.dilation two) (dilationProduct xs two))
      ((blockReadout a two l lo hi).tensor (orderedReadout two l lo hi xs))

theorem orderedReadout_information (xs : List (WeylBlock p)) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    (orderedReadout two l lo hi xs).information =
      ((xs.map WeylBlock.size).sum : ℝ) * (l * QIT.log2 ((p:ℝ)/Nat.sqrt p)) := by
  induction xs with
  | nil =>
    simp [orderedReadout, BasisReadout.information, uniformInformationBits]
  | cons a xs ih =>
    unfold orderedReadout
    rw [BasisReadout.pull_information, BasisReadout.tensor_information, blockReadout_information, ih]
    simp [add_mul]

/-- Exact measured one-use rate for the deterministic catalogue at every size. -/
theorem scheduled_readout_information (p H : ℕ) [Fact p.Prime] (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    (orderedReadout two l lo hi (orderedBlocks p H)).information =
      ((2*H : ℕ) : ℝ) * (l * QIT.log2 ((p:ℝ)/Nat.sqrt p)) := by
  rw [orderedReadout_information, ordered_size]

end Nonadditivity.DeterministicCatalogue
