import CapacityGap.CurrentWeightedForm
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A finite net for all row distributions. The spare symbol records unused
integer mass, so a rounded row is a multiset of size p on p+1 symbols. -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

abbrev RoundedRow (p : ℕ) := Sym (Option (ZMod p)) p

theorem rounded_card (p : ℕ) [Fact p.Prime] : Fintype.card (RoundedRow p) ≤ 2^(2*p) := by
  change Fintype.card (Sym (Option (ZMod p)) p) ≤ _
  rw [Sym.card_sym_eq_choose, Fintype.card_option, ZMod.card,
    show p+1+p-1 = 2*p by omega]
  exact Nat.choose_le_two_pow _ _

def roundedWeight (s : RoundedRow p) (y : ZMod p) : ℝ :=
  ((s.val.count (some y) : ℕ) + 1 : ℝ)/(2*p)

omit [Fact p.Prime] in
theorem roundedWeight_nonneg (s : RoundedRow p) (y : ZMod p) : 0 ≤ roundedWeight s y := by
  unfold roundedWeight
  positivity

theorem roundedWeight_sum (s : RoundedRow p) : ∑ y, roundedWeight s y ≤ 1 := by
  have all : ∑ z : Option (ZMod p), s.val.count z = p := by
    rw [Multiset.sum_count_eq_card (by simp), s.property]
  rw [Fintype.sum_option] at all
  have bound : ∑ y : ZMod p, s.val.count (some y) ≤ p := by omega
  have realBound : ∑ y : ZMod p, (s.val.count (some y):ℝ) ≤ (p:ℝ) := by exact_mod_cast bound
  simp only [roundedWeight, ← sum_div, sum_add_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]
  apply (div_le_iff₀ (by exact mul_pos (by norm_num) (Nat.cast_pos.mpr (Fact.out : p.Prime).pos))).2
  linarith

/-- Round every coordinate simultaneously, with at most a factor of two
loss, including when some coordinates have zero probability. -/
theorem rounded_exists (ν : ZMod p → ℝ) (lo : ∀ y, 0 ≤ ν y) (mass : ∑ y, ν y = 1) :
    ∃ s : RoundedRow p, ∀ y, ν y ≤ 2*roundedWeight s y := by
  classical
  let n (y : ZMod p) := ⌊(p:ℝ)*ν y⌋₊
  let T : Multiset (Option (ZMod p)) := ∑ y, Multiset.replicate (n y) (some y)
  have cardT : T.card = ∑ y, n y := by simp [T,Multiset.card_sum]
  have total : T.card ≤ p := by
    have realBound := Finset.sum_le_sum (s:=univ) fun (y : ZMod p) _ =>
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg p) (lo y))
    rw [← mul_sum, mass, mul_one] at realBound
    rw [cardT]
    exact_mod_cast realBound
  let R : RoundedRow p := ⟨T + Multiset.replicate (p-T.card) none, by
    simp only [Multiset.card_add,Multiset.card_replicate]; omega⟩
  have counts (y : ZMod p) : R.val.count (some y) = n y := by
    simp [R,T,Multiset.count_sum',Multiset.count_replicate]
  refine ⟨R,fun y => ?_⟩
  unfold roundedWeight
  rw [counts]
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hi : (p:ℝ)*ν y < (n y : ℝ)+1 := Nat.lt_floor_add_one _
  field_simp
  linarith

def heavyAnswers {q : ℕ} (s : Fin q → RoundedRow p) : Finset (Fin q → ZMod p) :=
  univ.filter fun y => ((p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, roundedWeight (s i) (y i)

theorem heavy_contains {q : ℕ} {ν : Fin q → ZMod p → ℝ} {s : Fin q → RoundedRow p}
    (lo : ∀ i y, 0 ≤ ν i y) (dom : ∀ i y, ν i y ≤ 2*roundedWeight (s i) y)
    (y : Fin q → ZMod p) (hit : (2*(p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, ν i (y i)) :
    y ∈ heavyAnswers s := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have weights := Finset.prod_le_prod (s:=univ) (fun i _ => lo i (y i)) (fun i _ => dom i (y i))
  rw [Finset.prod_mul_distrib] at weights
  simp only [prod_const,card_univ,Fintype.card_fin] at weights
  rw [mul_pow] at hit
  exact (mul_le_mul_iff_of_pos_left (pow_pos (by norm_num : (0:ℝ)<2) q)).mp (hit.trans weights)

theorem heavy_fraction {q : ℕ} (s : Fin q → RoundedRow p) :
    ((heavyAnswers s).card:ℝ)/Fintype.card (Fin q → ZMod p) ≤
      (((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹ := by
  let a := (p:ℝ)^(-0.93:ℝ)
  let w (y : Fin q → ZMod p) := ∏ i, roundedWeight (s i) (y i)
  have all : ∑ y, w y ≤ 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum]
    calc
      _ ≤ ∏ _ : Fin q, (1:ℝ) := Finset.prod_le_prod
        (fun i _ => sum_nonneg fun y _ => roundedWeight_nonneg (s i) y)
        (fun i _ => roundedWeight_sum (s i))
      _ = _ := by simp
  have mass : ((heavyAnswers s).card:ℝ)*a^q ≤ 1 := calc
    _ = ∑ _ ∈ heavyAnswers s, a^q := by simp
    _ ≤ ∑ y ∈ heavyAnswers s, w y := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ y, w y := sum_le_univ_sum_of_nonneg (fun y => prod_nonneg (fun i _ => roundedWeight_nonneg (s i) (y i)))
    _ ≤ _ := all
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  change _ / (p:ℝ)^q ≤ ((a*p)^q)⁻¹
  rw [mul_pow,mul_inv_rev,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by rw [←one_div]; exact (le_div_iff₀ (pow_pos ha q)).2 mass) (pow_nonneg hp.le _)

/-- Bit cost of the exceptional-word bound used in the record estimate. -/
theorem weighted_log_cutoff (p : ℕ) (big : 336 ≤ Real.log (p:ℝ)) :
    Real.logb 2 (weightedWordCutoff p:ℝ) ≤ 300*p := by
  have hl : 0 < Real.log (p:ℝ) := by linarith only [big]
  have pos : 0 < (p:ℝ) := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg p)).mp hl)
  have ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 200*(p:ℝ)/Real.log p)
  have scale := mul_le_mul_of_nonneg_right ceil.le hl.le
  rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at scale
  rw [weightedWordCutoff,weightedRankCutoff,Nat.cast_pow,Real.logb,Real.log_pow,
    div_le_iff₀ (Real.log_pos one_lt_two)]
  nlinarith only [scale, Real.log_le_sub_one_of_pos pos,
    mul_nonneg pos.le (show 0 ≤ 300*Real.log 2-201 by linarith only [Real.log_two_gt_d9])]

end Nonadditivity.NonadditiveList
