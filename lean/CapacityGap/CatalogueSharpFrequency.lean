import CapacityGap.CatalogueSharpForm

/-! The strengthened radial norm condition and its finite failure probability. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

/-- The finite trace moment with a freely chosen multiplier. -/
theorem scaled_norm_tail {p : ℕ} [Fact p.Prime] (h κ : ℕ) {α u : ℝ}
    (ha : α ∈ Set.Icc 0 1) (hu : 0 < u) :
    (((univ.filter (fun J : Forms p (2*h) => u * (Real.sqrt (1+((p:ℝ)-1)*α^2))^(2*h)
      ≤ ‖RandomMoment.radialOperator J α‖)).card : ℝ) / Fintype.card (Forms p (2*h))) ≤
      (p:ℝ)^(2*h+4*κ^2) / u^(2*κ) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have base : 0 ≤ 1+((p:ℝ)-1)*α^2 := by positivity
  have bound := RandomMoment.fraction_large_regular_norm_grid (p:=p) h κ {α}
    (fun z hz => by obtain rfl := mem_singleton.mp hz; exact ha) u hu
  simpa only [pow_mul (Real.sqrt _) 2 h, Real.sq_sqrt base, mem_singleton, exists_eq_left,
    card_singleton, Nat.cast_one, one_mul, show (2*κ)*(2*κ)=4*κ^2 by ring] using bound

/-- With κ=floor(sqrt b), the norm test fails on at most p^(-2b) of all forms. -/
theorem sharp_norm_failure {p b : ℕ} [Fact p.Prime] (even : Even b) (hb : 16 ≤ b)
    {α : ℝ} (ha : α ∈ Set.Icc 0 1) :
    (((univ.filter (fun J : Forms p b =>
      sharpNormThreshold p b α ≤ ‖RandomMoment.radialOperator J α‖)).card : ℝ) /
      Fintype.card (Forms p b)) ≤ ((p:ℝ)^(2*b))⁻¹ := by
  obtain ⟨h,rfl⟩ := even.two_dvd
  let b := 2*h
  let κ := b.sqrt
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp : 0 < (p:ℝ) := by linarith only [hp]
  have sqrtSq := Real.sq_sqrt (Nat.cast_nonneg b)
  have sqLo : (κ:ℝ)^2 ≤ b := by exact_mod_cast Nat.sqrt_le' b
  have sqHi : (b:ℝ) < ((κ:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' b
  have lo : (κ:ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le sqLo
  have hi : Real.sqrt b < (κ:ℝ)+1 :=
    (Real.sqrt_lt (Nat.cast_nonneg b) (by positivity)).mpr sqHi
  have four : 4 ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by exact_mod_cast hb)
  have cut : 3*Real.sqrt b ≤ 4*κ := by linarith only [hi,four]
  have expBound : (b:ℝ)+4*κ^2 - 4*Real.sqrt b*(2*κ) ≤ -(2*b) := by
    nlinarith only [sqrtSq, mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg κ : (0:ℝ) ≤ κ),
      mul_le_mul_of_nonneg_right cut (Real.sqrt_nonneg (b:ℝ))]
  refine (scaled_norm_tail (p:=p) h κ (u:=(p:ℝ)^(4*Real.sqrt b)) ha
    (Real.rpow_pos_of_pos pp _)).trans ?_
  change (p:ℝ)^(b+4*κ^2) / ((p:ℝ)^(4*Real.sqrt b))^(2*κ) ≤ ((p:ℝ)^(2*b))⁻¹
  rw [←Real.rpow_natCast, ←Real.rpow_mul_natCast pp.le, ←Real.rpow_sub pp,
    ←Real.rpow_natCast (p:ℝ) (2*b), ←Real.rpow_neg pp.le]
  apply Real.rpow_le_rpow_of_exponent_le hp
  push_cast
  exact expBound

end Nonadditivity.DeterministicCatalogue
