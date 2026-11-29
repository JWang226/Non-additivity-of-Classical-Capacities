import CapacityGap.Enumerator
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Uniform alternating forms and the Weyl phase of a word

An alternating form is sampled by independently choosing each strictly upper
triangular entry in `ZMod p`. The average phase of a fixed word is exactly the
indicator that every pair of its rows has vanishing signed pairing.
-/

noncomputable section
namespace Nonadditivity.RandomForm
open scoped BigOperators

variable {ι τ : Type*} [Fintype ι] [LinearOrder ι] [Fintype τ] [LinearOrder τ]

/-- Coordinates specifying an alternating matrix in the given ordered basis. -/
abbrev UpperPairs (ι : Type*) [LinearOrder ι] := {e : ι × ι // e.1 < e.2}

/-- Evaluate the alternating matrix with upper triangular entries `J`. -/
def alternating {K : Type*} [CommRing K] (J : UpperPairs ι → K) (v w : ι → K) : K :=
  ∑ e, J e * (v e.val.1 * w e.val.2 - v e.val.2 * w e.val.1)

/-- Signed pairing of two rows of the time-ordered word `W`. -/
def rowPairing {K : Type*} [CommRing K] (W : τ → ι → K) (e : UpperPairs ι) : K :=
  ∑ s, ∑ t, if s < t then W s e.val.1 * W t e.val.2 - W t e.val.1 * W s e.val.2 else 0

private theorem collect_phase {K : Type*} [CommRing K] (J : UpperPairs ι → K) (W : τ → ι → K) :
    (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0) = ∑ e, J e * rowPairing W e := by
  let f (s t : τ) (e : UpperPairs ι) := J e * (if s < t then
    W s e.val.1 * W t e.val.2 - W t e.val.1 * W s e.val.2 else 0)
  calc
    _ = ∑ s, ∑ t, ∑ e, f s t e := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : s < t <;> simp [f, h, alternating, mul_comm (W t _)]
    _ = ∑ s, ∑ e, ∑ t, f s t e := Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    _ = ∑ e, ∑ s, ∑ t, f s t e := Finset.sum_comm
    _ = _ := by simp only [rowPairing, Finset.mul_sum, f]

private theorem character_sum {p : ℕ} [NeZero p] {I : Type*} (s : Finset I) (f : I → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [his, AddChar.map_add_eq_mul, ih]

/-- Independence and additive-character orthogonality for a finite array of
uniform `ZMod p` entries. The character is the standard complex exponential. -/
theorem average_linear_character {p : ℕ} [NeZero p] (I : Type*) [Fintype I] [DecidableEq I]
    (c : I → ZMod p) :
    (∑ J : I → ZMod p, ZMod.stdAddChar (∑ i, J i * c i)) / (Fintype.card (I → ZMod p) : ℂ) =
      if ∀ i, c i = 0 then 1 else 0 := by
  classical
  simp_rw [character_sum]
  rw [← Fintype.prod_sum (fun i (x : ZMod p) => ZMod.stdAddChar (x * c i))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  by_cases h : ∀ i, c i = 0
  · simp [h, ZMod.card]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have zeroProd : (∏ i, (if c i = 0 then (Fintype.card (ZMod p) : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    push_cast
    rw [zeroProd, zero_div, if_neg h]

/-- Averaging the actual time-ordered alternating phase over all random forms
leaves precisely the words with pairwise isotropic rows. -/
theorem average_alternating_word_phase {p : ℕ} [NeZero p] (W : τ → ι → ZMod p) :
    (∑ J : UpperPairs ι → ZMod p,
      ZMod.stdAddChar (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0)) /
      (Fintype.card (UpperPairs ι → ZMod p) : ℂ) =
      if ∀ e, rowPairing W e = 0 then 1 else 0 := by
  simp_rw [collect_phase]
  exact average_linear_character _ _

/-- A space of words of length `t` is the span of `t` rows, allowing zero padding. -/
private theorem spanning_array {K : Type*} [Field K] {t : ℕ} (M : Submodule K (Fin t → K)) :
    ∃ X : Fin t → Fin t → K, Submodule.span K (Set.range X) = M := by
  let r := Module.finrank K M
  let v := Module.finBasis K M
  have hr : r ≤ t := by simpa [r] using M.finrank_le
  let X (i : Fin t) : Fin t → K := if h : i.val < r then (v ⟨i.val, h⟩).val else 0
  refine ⟨X, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    dsimp [X]
    split <;> simp_all
  · have hgen : Submodule.span K (Set.range (fun i => (v i).val)) = M := by
      change Submodule.span K (Set.range (M.subtype ∘ v)) = M
      rw [Set.range_comp, ← Submodule.map_span, v.span_eq, Submodule.map_subtype_top]
    rw [← hgen]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castLE hr, by simp [X]⟩

/-- At most `p^(t*t)` distinct subspaces of length-`t` words over a `p` element field. -/
theorem number_of_row_spaces {K : Type*} [Field K] [Fintype K] (t : ℕ)
    [Fintype (Submodule K (Fin t → K))] :
    Fintype.card (Submodule K (Fin t → K)) ≤ (Fintype.card K) ^ (t * t) := by
  classical
  have h := Fintype.card_le_of_surjective
    (fun X : Fin t → Fin t → K => Submodule.span K (Set.range X)) (spanning_array (t := t))
  simpa [Fintype.card_fun, Nat.pow_mul] using h

/-- Closure of the zero-sum and isotropy conditions under linear combinations of rows. -/
private theorem row_span_conditions {K : Type*} [Field K] {t m : ℕ}
    (X : Fin m → Fin t → K) (hc : ∀ i, ∑ s, X i s = 0)
    (hi : ∀ i j, (Enumerator.wordFormMatrix (Fin t) K).toBilin' (X i) (X j) = 0) :
    (∀ x ∈ Submodule.span K (Set.range X), ∑ s, x s = 0) ∧
    (∀ x ∈ Submodule.span K (Set.range X), ∀ y ∈ Submodule.span K (Set.range X),
      (Enumerator.wordFormMatrix (Fin t) K).toBilin' x y = 0) := by
  constructor
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hc i
    | zero => simp
    | add a b ha hb ia ib => simp [Finset.sum_add_distrib, ia, ib]
    | smul r a ha ia => simp [← Finset.mul_sum, ia]
  · intro x hx y hy
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem a b ha hb => obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; exact hi i j
    | zero_left | zero_right => simp
    | add_left _ _ _ _ _ _ ih jh | add_right _ _ _ _ _ _ ih jh => simp [ih, jh]
    | smul_left _ _ _ _ _ ih | smul_right _ _ _ _ _ ih => simp [ih]

/-- Weighted number of closed row arrays whose pairwise word phases vanish.
The exponent `4*b^2` in the subspace count is written as `(2*b)*(2*b)`. -/
theorem surviving_array_weight {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m b : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ X : Fin m → Fin (2*b) → K,
      if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, (∑ s, ∑ t,
        if s < t then X i s * X j t - X i t * X j s else 0) = 0) then
        ∏ i, z ^ (Finset.univ.filter (fun s => X i s ≠ 0)).card else 0) ≤
        (Fintype.card K : ℝ) ^ ((2*b)*(2*b)) * (1 + ((Fintype.card K : ℝ) - 1) * z^2) ^ (b*m) := by
  classical
  let V := Fin (2*b) → K
  let valid (M : Submodule K V) := (∀ x ∈ M, ∑ s, x s = 0) ∧
    ∀ x ∈ M, ∀ y ∈ M, (Enumerator.wordFormMatrix (Fin (2*b)) K).toBilin' x y = 0
  let Good := {M : Submodule K V // valid M}
  letI : Fintype (Submodule K V) := Fintype.ofFinite _
  letI : Fintype Good := Fintype.ofFinite _
  let w (x : V) := z ^ (Finset.univ.filter (fun s => x s ≠ 0)).card
  let base := 1 + ((Fintype.card K : ℝ) - 1) * z^2
  let f (M : Good) (x : V) := if x ∈ M.val then w x else 0
  have hw (M : Good) (x : V) : 0 ≤ f M x := by dsimp [f, w]; split <;> positivity
  have hrow (M : Good) : (∑ x : V, f M x) ≤ base^b := by
    letI : Fintype M.val := Fintype.ofFinite _
    have hsum : (∑ x : V, f M x) = ∑ x : M.val, w x.val := by
      change (∑ x : V, if x ∈ M.val then w x else 0) = _
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) w
    rw [hsum]
    exact Enumerator.isotropic_word_enumerator M.val M.property.1
      (fun x hx y hy => (Enumerator.wordFormMatrix_eval x y).symm.trans (M.property.2 x hx y hy)) z hz0 hz1
  calc
    _ ≤ ∑ X : Fin m → V, ∑ M : Good, ∏ i, f M (X i) := by
      apply Finset.sum_le_sum
      intro X _
      split_ifs with hX
      · have hspan := row_span_conditions X hX.1 (fun i j =>
          (Enumerator.wordFormMatrix_eval (X i) (X j)).trans (hX.2 i j))
        let M : Good := ⟨Submodule.span K (Set.range X), hspan⟩
        have hmem (i : Fin m) : X i ∈ M.val := Submodule.subset_span ⟨i, rfl⟩
        have hsingle := Finset.single_le_sum (f := fun M : Good => ∏ i, f M (X i))
          (fun M _ => Finset.prod_nonneg (fun i _ => hw M _)) (Finset.mem_univ M)
        simpa only [f, hmem, if_true, w] using hsingle
      · exact Finset.sum_nonneg (fun M _ => Finset.prod_nonneg (fun i _ => hw M _))
    _ = ∑ M : Good, ∑ X : Fin m → V, ∏ i, f M (X i) := Finset.sum_comm
    _ ≤ ∑ _M : Good, (base^b)^m := by
      apply Finset.sum_le_sum
      intro M _
      rw [← Fintype.prod_sum (fun (_ : Fin m) x => f M x)]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => hw M x)) (hrow M) m)
    _ = (Fintype.card Good : ℝ) * base^(b*m) := by simp [pow_mul]
    _ ≤ _ := by
      have hcount : Fintype.card Good ≤ (Fintype.card K) ^ ((2*b)*(2*b)) :=
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (number_of_row_spaces (2*b))
      have hk : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
      have hb : 0 ≤ base := by dsimp [base]; nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg z)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hb _)

end Nonadditivity.RandomForm
