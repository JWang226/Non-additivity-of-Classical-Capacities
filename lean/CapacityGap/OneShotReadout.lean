import CapacityGap.DeterministicReadout

/-! The joint Born law of the catalogue measurement, with all block coordinates
written as one vector. This keeps the flags and the individual outcomes needed
for decoding a codebook. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open ActualConsequences Operational Channels Entropy Dilation
open scoped Classical Matrix

abbrev BellFlags (p m : ℕ) := (Fin m → Bool) × (Fin m → (ZMod p)ˣ)
abbrev BellOutcome (p m : ℕ) := BellFlags p m × (Fin m → ZMod p)

private def splitVector (α : Type) (k n : ℕ) :
    (Fin (k+n) → α) ≃ (Fin k → α) × (Fin n → α) where
  toFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd k i))
  invFun v := Fin.append v.1 v.2
  left_inv v := by funext i; refine Fin.addCases ?_ ?_ i <;> simp
  right_inv v := by ext <;> simp

private def splitOutcome (p k n : ℕ) : BellOutcome p (k+n) ≃ BellOutcome p k × BellOutcome p n :=
  (((splitVector Bool k n).prodCongr (splitVector (ZMod p)ˣ k n)).trans
    (Equiv.prodProdProdComm _ _ _ _ ) |>.prodCongr (splitVector (ZMod p) k n)).trans
    (Equiv.prodProdProdComm _ _ _ _)

private def siteLaw {p h : ℕ} [Fact p.Prime] (hhp : h ≤ p) (l : ℝ)
    (b : Bool) (a : (ZMod p)ˣ) (z : ZMod p) : ℝ :=
  (if b then l else 1-l) * (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ *
    Bell.uniformOn (if b then (Dilation.symbols hhp a).map (Equiv.neg _).toEmbedding else Finset.univ) z

private theorem readout_sites {p h m : ℕ} [Fact p.Prime] (hhp : h ≤ p) (l : ℝ)
    (v : Fin m → ZMod p) (o : BellOutcome p m) :
    readoutLaw hhp l v o =
      ∏ i, siteLaw hhp l (o.1.1 i) (o.1.2 i) (o.2 i - v i) := by
  simp only [readoutLaw, BellReadout.maskMass, siteLaw, Finset.prod_mul_distrib, SubsetCapacity.prob,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Finset.prod_const, Finset.card_univ, inv_pow,
    Bell.uniformOn, BellReadout.noiseSupport, Fintype.prod_ite_zero, Fintype.mem_piFinset,
    Fintype.card_piFinset, Nat.cast_prod, Finset.prod_inv_distrib, bellErrors, Pi.sub_apply]

private theorem readout_split {p h k n : ℕ} [Fact p.Prime] (hhp : h ≤ p) (l : ℝ)
    (v : Fin (k+n) → ZMod p) (o : BellOutcome p (k+n)) :
    readoutLaw hhp l v o =
      readoutLaw hhp l ((splitVector _ k n) v).1 ((splitOutcome p k n) o).1 *
      readoutLaw hhp l ((splitVector _ k n) v).2 ((splitOutcome p k n) o).2 := by
  simp only [readout_sites]
  exact Fin.prod_univ_add _

variable {p : ℕ} [Fact p.Prime]

/-- Relabeling the measured outcomes and selecting the input for each Bell
label realizes the full additive noise law on one use of the channel pair. -/
structure BellCoordinates {T : FiniteQuantumChannel} (s : BasisReadout T) (m : ℕ) (l : ℝ) where
  input : (Fin m → ZMod p) → s.Message
  outcome : BellOutcome p m ≃ s.Outcome
  law : ∀ v o, s.law (input v) (outcome o) = readoutLaw (Nat.sqrt_le_self p) l v o

private def localCoordinates (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    BellCoordinates (p := p) (blockReadout a two l lo hi) a.size l := by
  refine ⟨id, Equiv.refl _, ?_⟩
  intro v o
  let B := a.bilinear
  let ha := ChartCore.matrix_isAlt (upper p a.form) two
  let hn := a.nondegenerate
  let X := a.weyl two
  let hd := Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size,two_mul]⟩
  let U := DualMask.displacement B ha hn X
  let W := fun y : Fin a.size → ZMod p => (U y : Matrix (Fin (p^(a.size/2))) (Fin (p^(a.size/2))) ℂ)
  let e := Fintype.equivOfCardEq ((Fintype.card_prod _ _).trans hd.symm)
  let orth := displacement_orthogonal B ha hn X
  let hpos := Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  let P := Flagged.maskChannel l lo hi U
  let Q := Dilation.partner hpos U
  let d := Fin (p^(a.size/2))
  let e₁ := Equiv.prodProdProdComm (Fin a.size → Bool) d (Fin a.size → (ZMod p)ˣ) d
  let e₂ := (Equiv.refl (BellFlags p a.size)).prodCongr e
  have same (ρ : DensityMatrix _) :
      ((P.tensor Q).output ρ).reindex (e₁.trans e₂) = (Dilation.readoutChannel l lo hi hpos U e).output ρ := by
    apply DensityMatrix.ext
    have h₁ := KrausChannel.reindex_map (P.tensor Q) (Equiv.refl _) e₁ ρ.matrix
    have h₂ := KrausChannel.reindex_map ((P.tensor Q).reindex (Equiv.refl _) e₁) (Equiv.refl _) e₂ ρ.matrix
    simp only [Matrix.reindex_refl_refl] at h₁ h₂
    exact (congrArg (Matrix.reindex e₂ e₂) h₁.symm).trans h₂.symm
  change basisProbability (BellDecode.basis W orth e)
    (((P.tensor Q).output (BellColumns.input W orth v)).reindex (e₁.trans e₂)) o = _
  rw [same]
  exact (Dilation.representation_readout B ha hn X two hd hpos (Nat.sqrt_le_self p) l lo hi).1 v o

def orderedCoordinates (two : (2 : ZMod p) ≠ 0) (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    (xs : List (WeylBlock p)) → BellCoordinates (p := p) (orderedReadout two l lo hi xs)
      ((xs.map WeylBlock.size).sum) l
  | [] => by
    letI : Unique (BellOutcome p 0) := uniqueOfSubsingleton default
    letI : Unique (Unit × Unit) := uniqueOfSubsingleton default
    let out : BellOutcome p 0 ≃ Unit × Unit := Equiv.ofUnique _ _
    refine ⟨fun _ => (), out, ?_⟩
    intro v o
    have h := BasisReadout.law_sum (orderedReadout two l lo hi []) ()
    change (∑ z : Unit × Unit, _) = 1 at h
    rw [Fintype.sum_unique] at h
    have unit : out o = default := Subsingleton.elim _ _
    change (orderedReadout two l lo hi []).law () (out o) = readoutLaw _ l (m := 0) v o
    rw [unit, readout_sites]
    simpa using h
  | a :: xs => by
    let left := localCoordinates a two l lo hi
    let right := orderedCoordinates two l lo hi xs
    let n := (xs.map WeylBlock.size).sum
    let split := splitVector (ZMod p) a.size n
    let cut := splitOutcome p a.size n
    refine ⟨fun v => (left.input (split v).1, right.input (split v).2),
      cut.trans (left.outcome.prodCongr right.outcome), ?_⟩
    intro v o
    apply Eq.trans _ (readout_split (k := a.size) (n := n) (Nat.sqrt_le_self p) l v o).symm
    simp only [orderedReadout, BasisReadout.pull_law, BasisReadout.tensor_law]
    exact congrArg₂ (· * ·) (left.law _ _) (right.law _ _)

def scheduledCoordinates (H : ℕ) (two : (2 : ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    BellCoordinates (p := p) (orderedReadout two l lo hi (orderedBlocks p H)) (2*H) l :=
  ordered_size p H ▸ orderedCoordinates two l lo hi (orderedBlocks p H)

end Nonadditivity.DeterministicCatalogue
