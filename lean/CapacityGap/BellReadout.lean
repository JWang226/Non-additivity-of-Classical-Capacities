import CapacityGap.Bell
import CapacityGap.Flagged
import Nonadditivity.BellOutput
import Nonadditivity.EntropyProducts
import Nonadditivity.QuantumHolevo

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/

noncomputable section

open scoped Matrix BigOperators Kronecker

namespace Nonadditivity.BellReadout

open Entropy Channels StateEnsembles

/-- The normalized Bell amplitudes of a trace-orthogonal error basis are the
columns of a unitary matrix. The indexing identifies the error labels with
the product basis. -/
theorem bell_columns_unitary {d : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
    (W : d × d → Matrix d d ℂ)
    (horth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0) :
    (Matrix.of fun (x a : d × d) =>
      (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ) * Flagged.bellAmplitude (W a) x) ∈
      unitary (Matrix (d × d) (d × d) ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.2
  ext a b : 1
  let r : ℝ := Real.sqrt (1 / (Fintype.card d : ℝ))
  have hr : r * r = 1 / (Fintype.card d : ℝ) := Real.mul_self_sqrt (by positivity)
  change (∑ x, star ((r : ℂ) * Flagged.bellAmplitude (W a) x) *
    ((r : ℂ) * Flagged.bellAmplitude (W b) x)) = _
  have ht (x) : star ((r : ℂ) * Flagged.bellAmplitude (W a) x) *
      ((r : ℂ) * Flagged.bellAmplitude (W b) x) =
      ((r*r : ℝ) : ℂ) * (star (Flagged.bellAmplitude (W a) x) * Flagged.bellAmplitude (W b) x) := by
    simp [mul_comm, mul_left_comm, mul_assoc]
  simp_rw [ht]
  rw [← Finset.mul_sum, Flagged.bell_overlap, horth, hr, Matrix.one_apply]
  split <;> simp [Fintype.card_ne_zero]

/-- A classical mixture of projectors onto the columns of a unitary is
diagonal in that unitary basis, with the mixing law as its eigenvalues. -/
theorem projector_mixture {I : Type*} [Fintype I] [DecidableEq I]
    (U : unitary (Matrix I I ℂ)) (p : I → ℝ) :
    (∑ a, (p a : ℂ) • Matrix.vecMulVec (fun i => (U : Matrix I I ℂ) i a)
      (star (fun i => (U : Matrix I I ℂ) i a))) =
    (U : Matrix I I ℂ) * Matrix.diagonal (fun a => (p a : ℂ)) * (star U : Matrix I I ℂ) := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
    Pi.star_apply, Matrix.of_apply, Matrix.mul_diagonal, Matrix.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Projective phases disappear in the Bell density matrix, leaving the
translated Bell label as the entire output of the two displacement branches. -/
theorem displaced_bell_projector {d G : Type*} [Fintype d] [AddCommGroup G]
    (W : G → Matrix d d ℂ) (phase : G → G → ℂ)
    (hadd : ∀ u v, W u * W v = phase u v • W (u + v))
    (hadj : ∀ u, (W u)ᴴ = W (-u)) (hphase : ∀ u v, Complex.normSq (phase u v) = 1)
    (a y z : G) (c : ℂ) :
    let A := (W y) ⊗ₖ ((W z).map (starRingEnd ℂ))
    let ψ := fun b => c • Flagged.bellAmplitude (W b)
    A * Matrix.vecMulVec (ψ a) (star (ψ a)) * Aᴴ =
      Matrix.vecMulVec (ψ (a+y-z)) (star (ψ (a+y-z))) := by
  dsimp only
  rw [BellOutput.conjugation_vecMulVec, Matrix.mulVec_smul,
    Flagged.weyl_bell_displacement W phase hadd hadj]
  let t := phase y a * phase (y+a) (-z)
  have ht : t * star t = 1 := by
    change t * (starRingEnd ℂ) t = 1
    rw [Complex.mul_conj]
    simp [t, Complex.normSq_mul, hphase]
  ext i j : 1
  change (c * (t * _)) * star (c * (t * _)) = (c * _) * star (c * _)
  simp only [star_mul]
  linear_combination (c * Flagged.bellAmplitude (W (a+y-z)) i *
    star (Flagged.bellAmplitude (W (a+y-z)) j) * star c) * ht

private theorem flagged_entropy {F G : Type*} [Fintype F] [Fintype G]
    (q : F → ℝ) (noise : F → G → ℝ) (hn : ∀ f, ∑ y, noise f y = 1) :
    shannon (fun x : F × G => q x.1 * noise x.1 x.2) =
      shannon q + ∑ f, q f * shannon (noise f) := by
  simp only [shannon, Fintype.sum_prod_type, mul_log_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hn, mul_one, mul_neg, Finset.sum_neg_distrib, neg_add_rev]
  ac_rfl

private theorem shannon_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : B → ℝ) :
    shannon (fun a => p (e a)) = shannon p :=
  congrArg Neg.neg (Equiv.sum_comp e (fun b => p b * Real.log (p b)))

variable {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]

/-- A flag-independent uniform input achieves the conditional entropy deficit
of every finite additive readout in a fixed unitary basis. Here `q` is the
flag law and `noise f` is the conditional displacement law for flag `f`. -/
theorem holevo_ge_flagged_additive
    (T : KrausChannel d (F × G) K) (input : G → DensityMatrix d)
    (U : unitary (Matrix (F × G) (F × G) ℂ))
    (q : F → ℝ) (noise : F → G → ℝ) (hq : ∑ f, q f = 1)
    (hn : ∀ f, ∑ y, noise f y = 1)
    (hout : ∀ a, (T.output (input a)).matrix =
      (U : Matrix _ _ ℂ) * Matrix.diagonal (fun x : F × G =>
        ((q x.1 * noise x.1 (x.2-a) : ℝ) : ℂ)) * (star U : Matrix _ _ ℂ)) :
    Real.log (Fintype.card G) - ∑ f, q f * shannon (noise f) ≤ T.holevo := by
  classical
  let e := (Fintype.equivFin G).symm
  let r : ℝ := (Fintype.card G : ℝ)⁻¹
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnorm : ∑ _a : Fin (Fintype.card G), r = 1 := by simp [r, hc]
  let E : Ensemble T.outputs := {
    size := Fintype.card G
    weight := fun _ => r
    weight_nonneg := fun _ => by dsimp [r]; positivity
    weight_sum := hnorm
    state := fun i => T.output (input (e i))
    state_mem := fun i => ⟨input (e i), rfl⟩ }
  have hshiftSum (f : F) (a : G) : ∑ y, noise f (y-a) = 1 := by
    simpa only [sub_eq_add_neg] using
      (Equiv.sum_comp (Equiv.addRight (-a)) (noise f)).trans (hn f)
  have hsingle (i : Fin (Fintype.card G)) : (E.state i).vonNeumann =
      shannon q + ∑ f, q f * shannon (noise f) := by
    rw [(E.state i).entropy_eq_shannon_of_diagonalization _ U (hout (e i))]
    rw [flagged_entropy q (fun f y => noise f (y - e i)) (fun f => hshiftSum f _)]
    congr 1
    exact Finset.sum_congr rfl fun f _ => congrArg (q f * ·)
      (by simpa only [sub_eq_add_neg] using
        shannon_equiv (Equiv.addRight (-(e i))) (noise f))
  have hflatten (x : F × G) :
      ∑ i : Fin (Fintype.card G), r * (q x.1 * noise x.1 (x.2 - e i)) = q x.1 * r := by
    rw [Equiv.sum_comp e (fun a => r * (q x.1 * noise x.1 (x.2 - a)))]
    have hsub := Equiv.sum_comp (Equiv.subLeft x.2) (noise x.1)
    change (∑ i, noise x.1 (x.2-i)) = ∑ i, noise x.1 i at hsub
    rw [← Finset.mul_sum, ← Finset.mul_sum, hsub, hn, mul_one, mul_comm]
  have hmean : E.average.matrix = (U : Matrix _ _ ℂ) *
      Matrix.diagonal (fun x : F × G => ((q x.1 * r : ℝ) : ℂ)) * (star U : Matrix _ _ ℂ) := by
    have hdiag : (∑ i : Fin (Fintype.card G), (r : ℂ) • Matrix.diagonal
        (fun x : F × G => ((q x.1 * noise x.1 (x.2-e i) : ℝ) : ℂ))) =
        Matrix.diagonal (fun x : F × G => ((q x.1 * r : ℝ) : ℂ)) := by
      ext x y : 1
      by_cases h : x = y
      · subst y
        simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_sum] using congrArg Complex.ofReal (hflatten x)
      · simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h]
    change ∑ i : Fin (Fintype.card G), (r : ℂ) • (T.output (input (e i))).matrix = _
    simp_rw [hout]
    rw [← hdiag, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have hru : ∑ _y : G, r = 1 := by simp [r, hc]
  have hHr : shannon (fun _ : G => r) = Real.log (Fintype.card G) := by
    simp [shannon, r, Real.log_inv, hc]
  have havg : E.average.vonNeumann = shannon q + Real.log (Fintype.card G) := by
    rw [E.average.entropy_eq_shannon_of_diagonalization _ U hmean,
      flagged_entropy q (fun _ _ => r) (fun _ => hru)]
    simp_rw [hHr]
    rw [← Finset.sum_mul, hq, one_mul]
  have hi : E.information = Real.log (Fintype.card G) - ∑ f, q f * shannon (noise f) := by
    unfold Ensemble.information
    rw [havg]
    simp_rw [hsingle]
    rw [← Finset.sum_mul, E.weight_sum, one_mul]
    ring
  rw [← hi]
  exact le_csSup (information_bddAbove T.outputs) ⟨E, rfl⟩

section DisplacementNoise

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]

/-- Conditional on one site's two flags, the difference of the displacements
is uniform on the negated list at retained sites and on the whole group
elsewhere. -/
private theorem difference_site (b : Bool) (H : Finset A) (hH : H.Nonempty) (v : A) :
    (∑ y, Bell.uniformOn (if b then {0} else Finset.univ) y *
      Bell.uniformOn H (y-v)) =
    Bell.uniformOn (if b then H.map (Equiv.neg A).toEmbedding else Finset.univ) v := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs := Equiv.sum_comp (Equiv.addRight (-v)) (Bell.uniformOn H)
    change (∑ x, Bell.uniformOn H (x + -v)) = ∑ x, Bell.uniformOn H x at hs
    simp only [Bell.uniformOn, Finset.mem_univ, if_true, Finset.card_univ, ← Finset.mul_sum]
    change _ * (∑ x, Bell.uniformOn H (x-v)) = _
    rw [show (∑ x, Bell.uniformOn H (x-v)) = 1 by simpa [sub_eq_add_neg, Bell.uniform_sums_one H hH] using hs, mul_one]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single (0 : A)]
    · simp [Bell.uniformOn]
    · intro y _ hy
      simp [Bell.uniformOn, hy]
    · simp

omit [Fintype A] [AddCommGroup A] in
private theorem uniform_product (S : I → Finset A) (v : I → A) :
    (∏ i, Bell.uniformOn (S i) (v i)) = Bell.uniformOn (Fintype.piFinset S) v := by
  classical
  simp only [Bell.uniformOn, Fintype.prod_ite_zero, Fintype.mem_piFinset,
    Fintype.card_piFinset, Nat.cast_prod, Finset.prod_inv_distrib]

/-- The conditional product-space convolution for the two independent noise
sources. It holds for each particular pair of reported flags. -/
theorem conditional_difference (b : I → Bool) (H : I → Finset A)
    (hH : ∀ i, (H i).Nonempty) (v : I → A) :
    (∑ y : I → A,
      (∏ i, Bell.uniformOn (if b i then {0} else Finset.univ) (y i)) *
      (∏ i, Bell.uniformOn (H i) (y i-v i))) =
    Bell.uniformOn (Fintype.piFinset (fun i =>
      if b i then (H i).map (Equiv.neg A).toEmbedding else Finset.univ)) v := by
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => Bell.uniformOn (if b i then {0} else Finset.univ) y *
    Bell.uniformOn (H i) (y-v i))]
  simp_rw [difference_site _ _ (hH _)]
  exact uniform_product _ v

end DisplacementNoise


section Masks

variable {m p h : ℕ} [NeZero p]

/-- The product list of possible difference displacements at the reported flag.
Retained sites use the reported list, and the remaining coordinates are uniform. -/
def noiseSupport (H : Fin m → Finset (ZMod p)) (b : Fin m → Bool) : Finset (Fin m → ZMod p) :=
  Fintype.piFinset (fun i => if b i then H i else Finset.univ)

/-- Bernoulli mask law for a single block. -/
def maskMass (retention : ℝ) (b : Fin m → Bool) : ℝ :=
  ∏ i, if b i then retention else 1 - retention

private theorem maskMass_sum (retention : ℝ) : ∑ b : Fin m → Bool, maskMass retention b = 1 := by
  unfold maskMass
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then retention else 1 - retention)]
  simp

/-- The paper's Bell ensemble achieves its stated one-use information if the
flagged output matrices have the indicated Bell-label displacement law. The
distribution of the reported lists is arbitrary. -/
theorem manuscript_readout_bound {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (T : KrausChannel d (((Fin m → Bool) × S) × (Fin m → ZMod p)) K)
    (input : (Fin m → ZMod p) → DensityMatrix d)
    (U : unitary (Matrix (((Fin m → Bool) × S) × (Fin m → ZMod p))
      (((Fin m → Bool) × S) × (Fin m → ZMod p)) ℂ))
    (retention : ℝ) (pr : S → ℝ) (hpr : ∑ s, pr s = 1)
    (H : S → Fin m → Finset (ZMod p)) (hh : 0 < h) (hH : ∀ s i, (H s i).card = h)
    (hout : ∀ a, (T.output (input a)).matrix = (U : Matrix _ _ ℂ) *
      Matrix.diagonal (fun x : ((Fin m → Bool) × S) × (Fin m → ZMod p) =>
      ((maskMass retention x.1.1 * pr x.1.2 *
        Bell.uniformOn (noiseSupport (H x.1.2) x.1.1) (x.2-a) : ℝ) : ℂ)) *
      (star U : Matrix _ _ ℂ)) :
    (m : ℝ) * retention * Real.log ((p : ℝ)/h) ≤ T.holevo := by
  classical
  let q := fun x : (Fin m → Bool) × S => maskMass retention x.1 * pr x.2
  let law := fun x : (Fin m → Bool) × S => Bell.uniformOn (noiseSupport (H x.2) x.1)
  have hq : ∑ x, q x = 1 := by
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, hpr, mul_one, maskMass_sum]
  have hsupport (x : (Fin m → Bool) × S) : (noiseSupport (H x.2) x.1).Nonempty := by
    apply Fintype.piFinset_nonempty.mpr
    intro i
    split
    · exact Finset.card_pos.mp ((hH _ _).symm ▸ hh)
    · exact Finset.univ_nonempty
  have hlaw (x) : ∑ y, law x y = 1 := Bell.uniform_sums_one _ (hsupport x)
  have hb := holevo_ge_flagged_additive T input U q law hq hlaw hout
  have hcard : (Fintype.card (Fin m → ZMod p) : ℝ) = (p : ℝ)^m := by simp
  have he (x) : shannon (law x) = Real.log ((noiseSupport (H x.2) x.1).card : ℝ) :=
    Bell.entropy_uniform _ (hsupport x)
  rw [hcard] at hb
  apply le_trans (le_of_eq ?_) hb
  calc
    (m : ℝ) * retention * Real.log ((p : ℝ)/h) =
        ∑ s, pr s * ((m : ℝ) * retention * Real.log ((p : ℝ)/h)) := by
      rw [← Finset.sum_mul, hpr, one_mul]
    _ = ∑ s, pr s * ∑ b, maskMass retention b *
          (Real.log ((p : ℝ)^m) - shannon (law (b,s))) := by
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [he]
      rw [← Bell.flaggedRate hh retention (H s) (hH s)]
      rfl
    _ = ∑ x, q x * (Real.log ((p : ℝ)^m) - shannon (law x)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [q, Finset.mul_sum, mul_left_comm, mul_assoc]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul]

end Masks

end Nonadditivity.BellReadout
