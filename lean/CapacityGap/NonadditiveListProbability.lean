import CapacityGap.NonadditiveListForms

/-! A uniform random alternating form satisfies the manuscript list property with
failure probability at most `4^m exp(-10m)`. -/

noncomputable section
namespace Nonadditivity.NonadditiveList

open Finset SchurRectangle RandomForm Filter Topology
open scoped Classical

private theorem tail_constant {p b q r ℓ k m : ℕ}
    (hp : 0 < p) (hl : 0 < ℓ) (big : 10^8 ≤ Real.log (p : ℝ))
    (hlen : Real.log (ℓ : ℝ) ≤ (9 / 10 : ℝ) * Real.log p + Real.log 2)
    (hrows : (m : ℝ) / 4 ≤ q) (hdim : (b : ℝ) * Real.log p ≤ 200 * m)
    (hr : (7 : ℝ) / 100 * q ≤ r) (hrq : r ≤ q)
    (hk : 300 * (p : ℝ) ≤ (k : ℝ) * Real.log p) :
    ((2 : ℝ) ^ p)^q * ((p : ℝ)^b)^k *
      ((2 : ℝ)^q * ((ℓ : ℝ)^r * (p : ℝ)^(q-r)) / (p : ℝ)^q)^k ≤ Real.exp (-10 * (m : ℝ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hl' : (0 : ℝ) < ℓ := by exact_mod_cast hl
  have hlog2 : Real.log 2 ≤ (694 : ℝ) / 1000 := by linarith [Real.log_two_lt_d9]
  have hcoeff : 0 ≤ Real.log (p : ℝ) / 10 - Real.log 2 := by linarith
  have hprod : ((7 : ℝ) / 100 * q) * (Real.log (p : ℝ) / 10 - Real.log 2) ≤
      (r : ℝ) * (Real.log (p : ℝ) - Real.log (ℓ : ℝ)) :=
    mul_le_mul hr (by linarith) hcoeff (by positivity)
  have hdim' : (b : ℝ) * Real.log (p : ℝ) ≤ 800 * q := by linarith
  have exponent : (5 : ℝ) / 1000 * q * Real.log (p : ℝ) ≤
      (r : ℝ) * (Real.log (p : ℝ)-Real.log (ℓ : ℝ)) - q * Real.log 2 - b * Real.log (p : ℝ) := by
    have s := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) q)
    have t := mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α := ℝ) q)
    nlinarith only [s, t, hprod, hdim']
  have hn : (2000 : ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos hp']
  have final_exponent : (q : ℝ) * p * Real.log 2 -
      k * ((r : ℝ) * (Real.log (p : ℝ) - Real.log (ℓ : ℝ)) -
        q * Real.log 2 - b * Real.log (p : ℝ)) ≤ -10 * (m : ℝ) := by
    have t1 := mul_le_mul_of_nonneg_left exponent (Nat.cast_nonneg (α := ℝ) k)
    have t2 := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) q)
    have t3 := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ (q : ℝ) * p by positivity)
    have t4 := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) q)
    nlinarith only [t1, t2, t3, t4, hrows]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp]
  repeat first | rw [Real.log_mul (by positivity) (by positivity)] |
               rw [Real.log_div (by positivity) (by positivity)] | rw [Real.log_pow]
  rw [Nat.cast_sub hrq]
  linarith only [final_exponent]

private def width (p : ℕ) := ⌈(p : ℝ)^((9 : ℝ)/10)⌉₊

private def badColor {p m : ℕ} [Fact p.Prime] (a : Fin m → Fin 4) :
    Finset (UpperPairs (Fin m) → ZMod p) :=
  let X := scheme (ZMod p) a
  ListRecovery.badOn X.row X.col X.disjoint X.correction
    ⌈(7 : ℝ)/100 * X.queries⌉₊ (width p) (rankCutoff p)

private theorem color_fraction {p m : ℕ} [Fact p.Prime] (a : Fin m → Fin 4)
    (big : 10^8 ≤ Real.log (p : ℝ))
    (hq : (m : ℝ)/4 ≤ (positions a 2).card)
    (hb : ((positions a 1).card : ℝ) * Real.log p ≤ 200 * m) :
    ((badColor (p := p) a).card : ℝ) / Fintype.card (UpperPairs (Fin m) → ZMod p) ≤
      Real.exp (-10 * (m : ℝ)) := by
  let K := ZMod p
  let X := scheme K a
  let r := ⌈(7 : ℝ)/100 * X.queries⌉₊
  let V := Fin X.added → K
  letI : Fintype (V →ₗ[K] (Fin X.queries → K)) :=
    Fintype.ofEquiv (Matrix (Fin X.queries) (Fin X.added) K) Matrix.toLin'.toEquiv
  let E := ListRecovery.badRectangles K V X.queries r (width p) (rankCutoff p)
  have heq : badColor (p := p) a = univ.filter (fun J =>
      (ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J).toLin' ∈ E) := by
    ext J
    simp [badColor, ListRecovery.badOn, E, ListRecovery.badRectangles, X, K, r, V]
  rw [heq, ListRecovery.corrected_fraction]
  apply (ListRecovery.bad_fraction (K := K) (V := V) X.queries r (width p) (rankCutoff p)).trans
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  let u := (p : ℝ) ^ ((9 : ℝ)/10)
  have hu : 1 ≤ u := Real.one_le_rpow hp1 (by norm_num)
  have hl : 0 < width p := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hu)
  have hlen : Real.log (width p : ℝ) ≤ 9/10 * Real.log p + Real.log 2 := calc
    _ ≤ Real.log (2*u) := Real.log_le_log (by exact_mod_cast hl)
      (by change (⌈u⌉₊ : ℝ) ≤ _; linarith only [Nat.ceil_lt_add_one (show 0 ≤ u by linarith), hu])
    _ = _ := by rw [Real.log_mul (by norm_num) (by linarith : u ≠ 0)]; dsimp [u]; rw [Real.log_rpow hp]; ring
  have ht := (div_le_iff₀ (by linarith : 0 < Real.log (p : ℝ))).mp
    (Nat.le_ceil (300 * (p : ℝ) / Real.log p))
  have hr : (7 : ℝ)/100 * X.queries ≤ r := Nat.le_ceil _
  have hrq : r ≤ X.queries := Nat.ceil_le.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) X.queries])
  simpa [K, V] using tail_constant (b := X.added) (Fact.out : p.Prime).pos hl big hlen hq hb hr hrq ht

private theorem recovers_of_outside {p m : ℕ} [Fact p.Prime] (a : Fin m → Fin 4)
    {J : UpperPairs (Fin m) → ZMod p} (outside : J ∉ badColor a) :
    RecoversOn J (positions a 2) (positions a 1) (positions a 0) (wordCutoff p) := by
  intro D hD
  by_contra! too_many
  apply outside
  apply mem_filter.mpr
  refine ⟨mem_univ _, D, hD, ?_⟩
  let X := scheme (ZMod p) a
  have rect : ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J =
      residual J (positions a 2) (positions a 1) (positions a 0) := scheme_correct a J
  rw [ZMod.card, rect]
  simp only [ListRecovery.agreeing, mem_filter, mem_univ, true_and, Nat.ceil_le]
  convert! too_many using 1
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  dsimp only [scheme]
  constructor
  · intro hit
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    convert! hit using 1
    congr!
  · intro hit
    convert! (mem_filter.mp hit).2 using 1
    congr!

/-- All alternating forms that violate the manuscript property on at least
one of the allowed nonsingular cores. -/
def exceptional (p m : ℕ) [Fact p.Prime] : Finset (UpperPairs (Fin m) → ZMod p) :=
  univ.filter fun J => ¬OnForm J (wordCutoff p)

/-- The core, the queried coordinates, the added coordinates and the lists may
all be chosen after the form is drawn. -/
theorem exceptional_fraction (p m : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p : ℝ)) :
    ((exceptional p m).card : ℝ) / Fintype.card (UpperPairs (Fin m) → ZMod p) ≤
      (4 : ℝ)^m * Real.exp (-10 * (m : ℝ)) := by
  let goodSizes := univ.filter fun a : Fin m → Fin 4 =>
    (m : ℝ)/4 ≤ (positions a 2).card ∧ ((positions a 1).card : ℝ) * Real.log p ≤ 200 * m
  let total : ℝ := Fintype.card (UpperPairs (Fin m) → ZMod p)
  have contained : exceptional p m ⊆ goodSizes.biUnion (badColor (p := p)) := by
    intro J hJ
    by_contra outside
    apply (mem_filter.mp hJ).2
    intro a hq hb _
    apply recovers_of_outside a
    exact fun bad => outside (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hq, hb⟩, bad⟩)
  calc
    _ ≤ ((∑ a ∈ goodSizes, ((badColor (p := p) a).card) : ℕ) : ℝ) / total := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card contained).trans card_biUnion_le
    _ = ∑ a ∈ goodSizes, ((badColor (p := p) a).card : ℝ) / total := by rw [Nat.cast_sum, sum_div]
    _ ≤ ∑ _a ∈ goodSizes, Real.exp (-10 * (m : ℝ)) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hq,hb⟩ := (mem_filter.mp ha).2
      exact color_fraction a big hq hb
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast goodSizes.card_le_univ.trans (by simp : Fintype.card (Fin m → Fin 4) ≤ 4^m)

/-- For fixed prime the fraction of forms violating list recovery tends to zero
along every sequence of increasing dimensions. -/
theorem exceptional_tendsto (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p : ℝ)) :
    Tendsto (fun m => ((exceptional p m).card : ℝ) /
      Fintype.card (UpperPairs (Fin m) → ZMod p)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) (fun m => exceptional_fraction p m big)
  have exp : 4 < Real.exp (10 : ℝ) := by linarith [Real.add_one_le_exp (10 : ℝ)]
  have geom := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 4 / Real.exp (10 : ℝ))
    ((div_lt_one (Real.exp_pos _)).2 exp)
  convert geom using 1
  funext m
  rw [mul_comm (-10 : ℝ), Real.exp_nat_mul, Real.exp_neg, ← mul_pow, div_eq_mul_inv]

end Nonadditivity.NonadditiveList
