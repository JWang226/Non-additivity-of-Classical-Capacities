import Mathlib.Data.ZMod.Basic
import Nonadditivity.ChannelExtensions

/-! # Classical flags for random-unitary Kraus channels

When a Kraus outcome is sampled, the channel stores its reported label in an
orthogonal output register. Different outcomes may carry the same label. -/

noncomputable section

open scoped Matrix BigOperators Kronecker ComplexConjugate

namespace Nonadditivity.Flagged

open Channels

variable {d F K : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F] [Fintype K]

/-- Attach an orthogonal classical label to each Kraus amplitude. -/
def attach (T : KrausChannel d d K) (flag : K → F) : KrausChannel d (F × d) K where
  kraus k := (selector (ι := d) (flag k))ᴴ * T.kraus k
  complete := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      ∑ k, (T.kraus k)ᴴ * selector (ι := d) (flag k) * ((selector (ι := d) (flag k))ᴴ * T.kraus k) =
          ∑ k, (T.kraus k)ᴴ * (selector (ι := d) (flag k) * (selector (ι := d) (flag k))ᴴ) * T.kraus k := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by simpa [selector_mul_adjoint] using T.complete

omit [Fintype F] in
private theorem attach_entry (A : Matrix d d ℂ) (z a b : F) (i j : d) :
    ((selector (ι := d) z)ᴴ * A * selector (ι := d) z) (a, i) (b, j) =
      if z = a ∧ z = b then A i j else 0 := by
  classical
  by_cases ha : z = a <;> by_cases hb : z = b <;> subst_vars <;>
    simp_all [Matrix.mul_apply, Matrix.conjTranspose_apply, selector, Prod.mk.injEq,
      eq_comm]

/-- The random-unitary channel with its classical outcome flag. -/
def channel (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) : KrausChannel d (F × d) K :=
  attach (KrausChannel.randomUnitary p hp hs U) flag

/-- Diagonal flag blocks contain their weighted conjugates. Off-diagonal flag
blocks vanish. -/
theorem channel_entry (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F)
    (X : Matrix d d ℂ) (a b : F) (i j : d) :
    ((channel p hp hs U flag).map X) (a,i) (b,j) =
      if a = b then ∑ k, if flag k = a then
        (p k : ℂ) * ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ) i j else 0 else 0 := by
  let T := KrausChannel.randomUnitary p hp hs U
  have hmap : (channel p hp hs U flag).map X =
      ∑ k, (selector (ι := d) (flag k))ᴴ * (T.kraus k * X * (T.kraus k)ᴴ) * selector (ι := d) (flag k) := by
    simp only [channel, attach, KrausChannel.map, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, T]
  have hterm (k : K) : T.kraus k * X * (T.kraus k)ᴴ =
      (p k : ℂ) • ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ) := by
    simp only [T, KrausChannel.randomUnitary, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
  rw [hmap, Matrix.sum_apply]
  simp_rw [attach_entry, hterm, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = b
  · subst b
    simp
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (fun hz => h (hz.1.symm.trans hz.2))

/-- There is a trace-preserving finite Kraus channel with precisely these flags
and conditional output matrices. -/
theorem exists_channel (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F) :
    ∃ T : KrausChannel d (F × d) K, ∀ (X : Matrix d d ℂ) (a b : F) (i j : d),
      (T.map X) (a,i) (b,j) = if a = b then ∑ k, if flag k = a then
        (p k : ℂ) * ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ) i j else 0 else 0 :=
  ⟨channel p hp hs U flag, channel_entry p hp hs U flag⟩

/-- The law of the visible flag on a trace-one input, obtained by tracing its
diagonal output block. -/
theorem flag_probability (p : K → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (U : K → unitary (Matrix d d ℂ)) (flag : K → F)
    (X : Matrix d d ℂ) (hX : X.trace = 1) (a : F) :
    (∑ i, ((channel p hp hs U flag).map X) (a,i) (a,i)) =
      ∑ k, if flag k = a then (p k : ℂ) else 0 := by
  simp only [channel_entry, if_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : flag k = a
  · simp only [if_pos hk, ← Finset.mul_sum]
    change (p k : ℂ) * ((U k : Matrix d d ℂ) * X * (U k : Matrix d d ℂ)ᴴ).trace = _
    rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self,
      Matrix.one_mul, hX, mul_one]
  · simp [hk]

/-- The entries of a matrix, read as amplitudes of a vector on two copies.
Applying this map to `U` gives `(U ⊗ I) Φ` for unnormalized `Φ`. -/
def bellAmplitude (A : Matrix d d ℂ) : d × d → ℂ := fun ij => A ij.1 ij.2

omit [DecidableEq d] in
/-- Local unitary displacements transform a Bell amplitude by left and right
matrix multiplication. This identity also holds for arbitrary linear maps. -/
theorem bell_displacement (Y Z A : Matrix d d ℂ) :
    (Y ⊗ₖ (Z.map (starRingEnd ℂ))) *ᵥ bellAmplitude A =
      bellAmplitude (Y * A * Zᴴ) := by
  ext ⟨i,j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.map_apply, bellAmplitude, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  change Y i l * star (Z j k) * A l k = Y i l * A l k * star (Z j k)
  ring

/-- The Bell amplitude of `A` is obtained by acting with `A` on the first
factor of the standard Bell vector. The scalar permits normalized vectors. -/
theorem bellAmplitude_from_standard (A : Matrix d d ℂ) (c : ℂ) :
    (A ⊗ₖ (1 : Matrix d d ℂ)) *ᵥ (c • (Entropy.bellVector : d × d → ℂ)) =
      c • bellAmplitude A := by
  rw [Matrix.mulVec_smul]
  apply congrArg (c • ·)
  have hf : bellAmplitude (1 : Matrix d d ℂ) = Entropy.bellVector := by
    ext ⟨i,j⟩
    simp [bellAmplitude, Entropy.bellVector, Matrix.one_apply]
  have h := bell_displacement A (1 : Matrix d d ℂ) 1
  rw [hf] at h
  simpa using h

omit [DecidableEq d] in
/-- Bell amplitudes have exactly the trace inner products of their matrix
labels. Weyl trace orthogonality thus gives orthogonal Bell outputs. -/
theorem bell_overlap (A B : Matrix d d ℂ) :
    (∑ x, star (bellAmplitude A x) * bellAmplitude B x) = (Aᴴ * B).trace := by
  simp only [Fintype.sum_prod_type, bellAmplitude, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

omit [DecidableEq d] in
/-- In a Weyl family with projective addition and adjoint symmetry, the
displaced Bell label is `a + y - z`. The explicit multiplier records the two
phases in the projective Weyl product. -/
theorem weyl_bell_displacement {G : Type*} [AddCommGroup G]
    (W : G → Matrix d d ℂ) (phase : G → G → ℂ)
    (hadd : ∀ u v, W u * W v = phase u v • W (u + v))
    (hadj : ∀ u, (W u)ᴴ = W (-u)) (a y z : G) :
    ((W y) ⊗ₖ ((W z).map (starRingEnd ℂ))) *ᵥ bellAmplitude (W a) =
      (phase y a * phase (y + a) (-z)) • bellAmplitude (W (a + y - z)) := by
  rw [bell_displacement, hadj, hadd, Matrix.smul_mul, hadd, smul_smul]
  rw [add_comm a y, sub_eq_add_neg]
  rfl


section Manuscript

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent coordinate sampling, followed by the unitary specified by the
sampled word. Only the reported coordinate labels enter the classical output. -/
def independentChannel {A : Type*} (p : K → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hs : ∑ k, p k = 1) (report : K → F) (displacement : K → A)
    (U : (ι → A) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → F) × d) (ι → K) :=
  channel (fun x => ∏ i, p (x i))
    (fun x => Finset.prod_nonneg (fun i _ => hp (x i)))
    (by rw [← Fintype.prod_sum]; simp [hs])
    (fun x => U (displacement ∘ x)) (fun x => report ∘ x)

/-- The first displacement channel. Each site reports a Bernoulli mask bit.
A retained site has zero displacement. At all other sites a uniform symbol
is used. The auxiliary symbol drawn at retained sites is discarded. -/
def maskChannel {p : ℕ} [NeZero p] (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → Bool) × d) (ι → Bool × ZMod p) :=
  independentChannel
    (fun k : Bool × ZMod p => (if k.1 then r else 1-r) / (p : ℝ))
    (fun k => div_nonneg (by split <;> linarith) (Nat.cast_nonneg _))
    (by
      have h : (p : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
      simp [Fintype.sum_prod_type, ZMod.card, h, div_eq_mul_inv, mul_left_comm]
      field_simp
      ring)
    Prod.fst (fun k => if k.1 then 0 else k.2) U

/-- A one-site flag for the second channel is a subset of the alphabet having
exactly the specified size. -/
abbrev SubsetFlag (p h : ℕ) [NeZero p] := {s : Finset (ZMod p) // s.card = h}

/-- Sampling a flag together with one of its elements gives each flag exactly
`h` equally likely outcomes. -/
abbrev SubsetSample (p h : ℕ) [NeZero p] := (s : SubsetFlag p h) × ↥s.1

private theorem sample_nonempty {p h : ℕ} [NeZero p] (hh : 0 < h) (hp : h ≤ p) :
    Nonempty (SubsetSample p h) := by
  classical
  have hsize : h ≤ (Finset.univ : Finset (ZMod p)).card := by simpa using hp
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (hs.symm ▸ hh)
  exact ⟨⟨⟨s, hs⟩, ⟨a, ha⟩⟩⟩

/-- The second displacement channel. Each coordinate samples a uniform subset
and a uniform symbol in that subset. Entrywise complex conjugation implements
the prescribed conjugate displacement. -/
def subsetChannel {p h : ℕ} [NeZero p] (hh : 0 < h) (hp : h ≤ p)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) :
    KrausChannel d ((ι → SubsetFlag p h) × d) (ι → SubsetSample p h) := by
  classical
  letI := sample_nonempty hh hp
  exact (independentChannel (fun _ : SubsetSample p h => (Fintype.card (SubsetSample p h) : ℝ)⁻¹)
    (fun _ => by positivity) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast Fintype.card_ne_zero) Sigma.fst
    (fun k => (k.2 : ZMod p)) U).conjugate

end Manuscript

end Nonadditivity.Flagged
