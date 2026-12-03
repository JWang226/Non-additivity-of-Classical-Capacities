import CapacityGap.DeterministicCatalogueBounds
import CapacityGap.DeterministicChannelsPartition

/-! Actual channel products in the fixed coordinate order of the entry oracle. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency ActualConsequences Channels Operational RegularizedHolevo
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- The order is independent of every goodness test: all ranks in each complete
cycle, then the standard two-coordinate padding pairs. -/
def orderedBlocks (p H : ℕ) [Fact p.Prime] : List (WeylBlock p) :=
  let h := halfWidth p H
  let oneCycle := List.ofFn (fun i : Fin (count p h) => WeylBlock.mk h (catalogue p h i))
  (List.replicate (copies p H) oneCycle).flatten ++
    List.replicate (paddingPairs p H) ⟨1,paddingForm p⟩

def blockBad (α l : ℝ) (a : WeylBlock p) : Bool := decide (a.half = 1 ∨ ¬Passes α l (upper p a.form))

private theorem sum_weights (H : ℕ) (w : WeylBlock p → ℕ) :
    ((orderedBlocks p H).map w).sum =
      copies p H * ∑ k : Fin (count p (halfWidth p H)), w ⟨halfWidth p H,catalogue p _ k⟩ +
      paddingPairs p H * w ⟨1,paddingForm p⟩ := by
  simp [orderedBlocks, List.map_flatten, List.sum_flatten, List.sum_replicate, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

theorem ordered_size (p H : ℕ) [Fact p.Prime] :
    ((orderedBlocks p H).map WeylBlock.size).sum = 2*H := by
  rw [sum_weights]
  simpa [WeylBlock.size, Nat.mul_assoc] using size p H

private theorem filtered_sum {α : Type*} (L : List α) (w : α → ℕ) (P : α → Bool) :
    ((L.filter P).map w).sum = (L.map (fun a => if P a then w a else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases ha : P a <;> simp [ha, ih]

/-- The factors removed in the product estimate carry exactly the exceptional
coordinate count obtained from the ambient matrix. -/
theorem filtered_size (H : ℕ) (wide : 1 < halfWidth p H) (α l : ℝ) :
    (((orderedBlocks p H).filter (blockBad α l)).map WeylBlock.size).sum = E p H α l := by
  let h := halfWidth p H
  have he := exceptional_sites p H (Passes α l)
  rw [E, he, filtered_sum, sum_weights]
  have hn : h ≠ 1 := ne_of_gt wide
  change copies p H * (∑ k : Fin (count p h), if blockBad α l ⟨h,catalogue p h k⟩ then 2*h else 0) +
    paddingPairs p H*(if blockBad α l ⟨1,paddingForm p⟩ then 2*1 else 0) = _
  simp only [blockBad, decide_eq_true_eq, hn, false_or, true_or, ↓reduceIte, Nat.mul_one]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [count_filtered_ranks p h (fun J => ¬Passes α l J)]
  dsimp only [h]
  simp only [Nat.cast_id]
  ring

theorem ordered_dimensions (p H : ℕ) [Fact p.Prime] (two : (2:ZMod p) ≠ 0)
    (l : ℝ) (lo : 0 ≤ l) (hi : l ≤ 1) :
    let X := orderedBlocks p H
    let P := maskProduct X two l lo hi
    let Q := dilationProduct X two
    Fintype.card (P.Input × Q.Input) = p^(2*H) ∧
      Fintype.card (P.Output × Q.Output) = (2*p*(p-1))^(2*H) := by
  simpa only [ordered_size] using product_dimensions (orderedBlocks p H) two l lo hi


/-- All coordinates in the kept list belong to passing catalogue blocks. -/
theorem kept_blocks_pass (H : ℕ) (α l : ℝ) {a : WeylBlock p}
    (ha : a ∈ (orderedBlocks p H).filter (fun x => !blockBad α l x)) :
    Passes α l (upper p a.form) := by
  have hf := (List.mem_filter.mp ha).2
  by_contra hn
  simp [blockBad, hn] at hf

/-- Capacity of the deterministic channel pair, conditional only on the finite
separate-rate estimate for its good subproduct. The catalogue size threshold,
the exceptional-coordinate count and the finite-size error have been discharged. -/
theorem explicit_bell_gap_of_good_bound {H : ℕ} (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : thresholdSize p ≤ 2*H) (two : (2:ZMod p) ≠ 0) {α l : ℝ}
    (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    let X := orderedBlocks p H
    let kept := X.filter (fun a => !blockBad α l a)
    let R := l * QIT.log2 ((p : ℝ)/Nat.sqrt p)
    let err := 4 * ((2*halfWidth p H : ℕ) : ℝ)^(-(1/8:ℝ))
    (∀ r s, normalizedPowerHolevo (maskProduct kept two l hl.1 hl.2).channel r +
       normalizedPowerHolevo (dilationProduct kept two).channel s ≤
       (G p H α l : ℝ)*(R - 1/(p:ℝ)^128 + err)) →
    (maskProduct X two l hl.1 hl.2).regularizedHolevo + (dilationProduct X two).regularizedHolevo +
      (2*H : ℕ)/(4*(p:ℝ)^128) ≤
      ((2*H : ℕ):ℝ) * R := by
  intro X kept R err hgood
  have ppos : 0 < p := (Fact.out : p.Prime).pos
  have one : 1 < p^4096 := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)
  have w := width_at_threshold big hm
  have wide : 1 < halfWidth p H := one.trans_le w
  have hE := filtered_size (p := p) H wide α l
  have hwidth : p^4096 ≤ 2*halfWidth p H := by omega
  have herr : err ≤ 4/(p:ℝ)^512 :=
    finite_size_error (by exact_mod_cast ppos) (by exact_mod_cast hwidth)
  have htotal := ordered_size p H
  have hgap := ordered_catalogue_bell_gap X (blockBad α l) two l hl.1 hl.2 err herr
  dsimp only at hgap
  rw [show (X.map WeylBlock.size).sum = _ from htotal,
      show ((X.filter (blockBad α l)).map WeylBlock.size).sum = _ from hE] at hgap
  apply hgap
  · have hmpos : 0 < 2*H := by
      have hwide := width_fits p H
      have hp3 : 3 ≤ p := by
        have : (3:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast ppos : 0 < (p:ℝ))]
        exact_mod_cast this
      have hc : 0 < count p (halfWidth p H) := (pow_pos (by decide : 0 < 2) _).trans_le (count_lower p hp3 _)
      exact (Nat.mul_pos (by omega : 0 < 2*halfWidth p H) hc).trans_le
        (hwide.trans (Nat.sqrt_le_self _))
    have := (div_le_iff₀ (by exact_mod_cast hmpos : 0 < ((2*H : ℕ):ℝ))).mp
      (explicit_exceptional_fraction big hm ha hl)
    exact this.trans_eq (by ring)
  · have part : (G p H α l : ℝ) + E p H α l = (2*H : ℕ) := by exact_mod_cast coordinates_partition p H α l
    rw [show (((2*H : ℕ):ℝ) - E p H α l) = G p H α l by linarith only [part]]
    exact hgood

end Nonadditivity.DeterministicCatalogue
