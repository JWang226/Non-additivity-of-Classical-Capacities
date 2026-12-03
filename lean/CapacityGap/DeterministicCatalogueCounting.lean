import CapacityGap.DeterministicCatalogueLayout
import CapacityGap.ChartCore

/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

def nonsingular (b : ℕ) := (ChartCore.singular (ZMod p) b)ᶜ

theorem mem_nonsingular {b : ℕ} (J : RandomForm.UpperPairs (Fin b) → ZMod p) :
    J ∈ nonsingular p b ↔ (ChartCore.matrix J).det ≠ 0 := by
  simp only [nonsingular, Finset.mem_compl, ChartCore.singular, mem_filter, mem_univ, true_and, not_not]
  exact LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.symm.trans
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero

/-- Identify the matrix subtype with the nonsingular upper-coordinate sample space. -/
def upperEquiv (b : ℕ) : Form (ZMod p) b ≃ ↥(nonsingular p b) where
  toFun A := ⟨upper p A, (mem_nonsingular p _).mpr (by simpa using A.property.2)⟩
  invFun J := ⟨ChartCore.matrix J.val, ⟨fun i => by simp [ChartCore.matrix],
    ChartCore.entry_skew J.val⟩, (mem_nonsingular p _).mp J.property⟩
  left_inv A := Subtype.ext (matrix_upper p A)
  right_inv J := by
    apply Subtype.ext
    funext ⟨⟨i,j⟩,hlt⟩
    simp [upper, ChartCore.matrix, hlt]

def rankEquiv (h : ℕ) : Fin (count p h) ≃ ↥(nonsingular p (2*h)) :=
  (catalogue p h).trans (upperEquiv p _)

theorem count_eq_card (h : ℕ) : count p h = (nonsingular p (2*h)).card := by
  simpa using Fintype.card_congr (rankEquiv p h)

private def selectedRanks (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop) :
    {k : Fin (count p h) // P (upper p (catalogue p h k))} ≃
    ↥((nonsingular p (2*h)).filter P) :=
  ((rankEquiv p h).subtypeEquiv (p := fun k => P (upper p (catalogue p h k)))
    (q := fun J => P J.val) (fun _ => Iff.rfl)).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (Equiv.subtypeEquivRight fun _ => Finset.mem_filter.symm))

private theorem count_filtered_classical (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop) :
    (univ.filter (fun k => P (upper p (catalogue p h k)))).card =
      ((nonsingular p (2*h)).filter P).card := by
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_coe] using Fintype.card_congr (selectedRanks p h P)

theorem count_filtered_ranks (h : ℕ) (P : (RandomForm.UpperPairs (Fin (2*h)) → ZMod p) → Prop)
    [dJ : DecidablePred P] [dk : DecidablePred (fun k => P (upper p (catalogue p h k)))] :
    (univ.filter (fun k => P (upper p (catalogue p h k)))).card = ((nonsingular p (2*h)).filter P).card := by
  let d₁ := fun k => Classical.propDecidable (P (upper p (catalogue p h k)))
  let d₂ := fun J => Classical.propDecidable (P J)
  exact (congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ dk d₁)).trans
    ((count_filtered_classical p h P).trans
      (congrArg Finset.card (@Finset.filter_congr_decidable _ _ _ d₂ dJ)))

private def tagged {p h q f : ℕ} (P : Fin (count p h) → Prop) : Key p h q f → Prop
  | .inl (_,_,k) => P k
  | .inr _ => False

private def taggedKeys {p h q f : ℕ} (P : Fin (count p h) → Prop) :
    (Fin (2*h) × Fin q × {k // P k}) ≃ {i : Key p h q f // tagged P i} where
  toFun x := ⟨.inl (x.1,x.2.1,x.2.2.val), x.2.2.property⟩
  invFun
    | ⟨.inl (i,r,k),hk⟩ => (i,r,⟨k,hk⟩)
    | ⟨.inr _,hk⟩ => False.elim hk
  left_inv _ := rfl
  right_inv
    | ⟨.inl (_,_,_),_⟩ => rfl
    | ⟨.inr _,hk⟩ => False.elim hk

/-- A physical site belongs to a catalogue block whose upper entries satisfy `P`. -/
def sitePasses (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) (i : Fin (2*H)) :
    Prop := tagged (fun k => P (upper p (catalogue p _ k))) (site p H i)

/-- Every selected form supplies one block in each copy; padding contributes no sites. -/
theorem passing_sites (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) :
    (univ.filter (sitePasses p H P)).card =
      (2*halfWidth p H)*copies p H*((nonsingular p (2*halfWidth p H)).filter P).card := by
  let h := halfWidth p H
  let T := fun k => P (upper p (catalogue p h k))
  let e := ((site p H).subtypeEquiv (p := sitePasses p H P) (q := tagged T) (fun _ => Iff.rfl)).trans
    ((taggedKeys T).symm.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (selectedRanks p h P))))
  rw [← Fintype.card_subtype (sitePasses p H P)]
  have he := Fintype.card_congr e
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.mul_assoc] using he


/-- The complement consists exactly of the failing catalogue blocks and the padding pairs. -/
theorem exceptional_sites (H : ℕ)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) :
    (univ.filter (fun i => ¬sitePasses p H P i)).card =
      (2*halfWidth p H)*copies p H*((nonsingular p (2*halfWidth p H)).filter (fun J => ¬P J)).card +
      2*paddingPairs p H := by
  have hi := Finset.card_filter_add_card_filter_not (s := univ) (sitePasses p H P)
  have hj := Finset.card_filter_add_card_filter_not (s := nonsingular p (2*halfWidth p H)) P
  rw [passing_sites, card_univ, Fintype.card_fin] at hi
  rw [← count_eq_card] at hj
  have hz := size p H
  have ha := congrArg (fun x => (2*halfWidth p H)*copies p H*x) hj
  dsimp only at ha
  rw [Nat.mul_add] at ha
  rw [show copies p H * count p (halfWidth p H) * (2 * halfWidth p H) =
    (2 * halfWidth p H)* copies p H * count p (halfWidth p H) by ring] at hz
  omega

private theorem weight_fraction (w bad total tail bound m : ℕ) {δ : ℝ}
    (hN : 0 < (total : ℝ)) (hm : 0 < (m : ℝ)) (fit : w*total ≤ m)
    (pad : tail ≤ bound) (hz : (bad : ℝ) / total ≤ δ) :
    ((w*bad+tail : ℕ) : ℝ)/m ≤ δ + (bound : ℝ)/m := by
  have hb := (div_le_iff₀ hN).mp hz
  have hδ : 0 ≤ δ := (div_nonneg (Nat.cast_nonneg bad) hN.le).trans hz
  have hw : (w : ℝ)*total ≤ m := by exact_mod_cast fit
  have ht : (tail : ℝ) ≤ bound := by exact_mod_cast pad
  rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
  push_cast
  linarith only [ht, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hw hδ]

/-- Transfer a conditional catalogue failure frequency to a fraction of physical sites.
Even if every padding site fails, its contribution is at most `floor(sqrt(m))/m`. -/
theorem exceptional_site_fraction (H : ℕ) (hp : 3 ≤ p) (hh : 0 < halfWidth p H)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) {δ : ℝ}
    (hδ : ((((nonsingular p (2*halfWidth p H)).filter (fun J => ¬P J)).card : ℕ) : ℝ) /
      (nonsingular p (2*halfWidth p H)).card ≤ δ) :
    (((univ.filter (fun i => ¬sitePasses p H P i)).card : ℝ) / (2*H : ℕ)) ≤
      δ + ((2*H).sqrt : ℝ) / (2*H : ℕ) := by
  let h := halfWidth p H
  let N := nonsingular p (2*h)
  let B := (N.filter (fun J => ¬P J)).card
  have hc : 0 < count p h := (pow_pos (by decide : 0 < 2) _).trans_le (count_lower p hp h)
  have hw := width_fits p H
  have hpad := (padding_lt (show 0 < halfWidth p H * count p (halfWidth p H) from
    Nat.mul_pos hh hc)).le.trans hw
  have hN : 0 < (N.card : ℝ) := by exact_mod_cast (count_eq_card p h ▸ hc)
  have hH : 0 < 2*H := by
    by_contra! hz
    have h0 : (2*H).sqrt = 0 := by simp [show 2*H=0 by omega]
    rw [h0] at hw
    have hper : 0 < period p (halfWidth p H) := Nat.mul_pos (by omega) hc
    omega
  have hH' : 0 < ((2*H : ℕ) : ℝ) := by exact_mod_cast hH
  have hsize : (2*h)*copies p H*N.card ≤ 2*H := by
    rw [show N.card = count p h from (count_eq_card p h).symm]
    have he := size p H
    dsimp [h]
    calc
      _ = copies p H*count p (halfWidth p H)*(2*halfWidth p H) := by ring
      _ ≤ _ := he ▸ Nat.le_add_right _ _
  rw [exceptional_sites]
  exact weight_fraction _ B N.card _ _ _ hN hH' hsize hpad hδ

end Nonadditivity.DeterministicCatalogue
