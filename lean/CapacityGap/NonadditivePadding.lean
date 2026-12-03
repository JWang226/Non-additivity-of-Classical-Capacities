import CapacityGap.NonadditiveEvenSize
import CapacityGap.UniformRadial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The extra coordinates in a containing square chart cost at most a
constant times the square root of the smaller dimension. -/

noncomputable section
namespace Nonadditivity.NonadditiveRestriction

open Filter Topology

private theorem dilation_overhead (p k : ℕ) (V : ℝ) (hk : 1 ≤ k) :
    let m : ℝ := 2 * (k : ℝ)
    let g := NonadditiveForm.nextIndex k
    let M : ℝ := 2 * (g : ℝ)^2
    M * (V + UniformRadial.slack p g) - m*V ≤
      Real.sqrt m * (8*|V| + 8*|Real.log p| + p) := by
  dsimp only
  let m : ℝ := 2 * k
  let g := NonadditiveForm.nextIndex k
  let M : ℝ := 2 * (g : ℝ)^2
  change M * (V + UniformRadial.slack p g) - m*V ≤ _
  have hm : 1 ≤ m := by
    dsimp [m]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hs : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr hm
  have hr : (k.sqrt : ℝ)^2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
  have hr' : (k.sqrt : ℝ) ≤ Real.sqrt m := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (by linarith)).2
    dsimp [m]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hg : (g : ℝ) = (k.sqrt : ℝ) + 1 := by simp [g, NonadditiveForm.nextIndex]
  have hg0 : (g : ℝ) ≠ 0 := by rw [hg]; positivity
  have hg' : (g : ℝ) ≤ 2 * Real.sqrt m := by linarith
  have diff : 0 ≤ M-m := by
    apply sub_nonneg.mpr
    dsimp [m, M, g]
    exact_mod_cast NonadditiveForm.le_square k
  have diff' : M-m ≤ 8 * Real.sqrt m := by
    dsimp [M, m] at *
    rw [hg]
    nlinarith
  have slack : M * UniformRadial.slack p g = 4 * Real.log p * g + ((p : ℝ)-1) := by
    simp only [M, UniformRadial.slack, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    field_simp
    ring
  have cost := (mul_le_mul_of_nonneg_left (le_abs_self V) diff).trans
    (mul_le_mul_of_nonneg_right diff' (abs_nonneg V))
  have logCost := (mul_le_mul_of_nonneg_right (le_abs_self (Real.log p)) (Nat.cast_nonneg g)).trans
    (mul_le_mul_of_nonneg_left hg' (abs_nonneg (Real.log p)))
  have primeCost := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) p)
  change M * (V + UniformRadial.slack p g) - m*V ≤ Real.sqrt m * _
  rw [mul_add, slack]
  linarith

/-- The mask shortfall survives restriction to every sufficiently large even
size. The dilation overhead per coordinate is at most \(m^{-1/8}\). -/
theorem padding_rates (p : ℕ) (B V ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let m : ℝ := 2 * (k : ℝ)
      let g := NonadditiveForm.nextIndex k
      let M : ℝ := 2 * (g : ℝ)^2
      M*(B-ε) ≤ m*(B-ε/2) ∧
      M*(V+UniformRadial.slack p g) ≤ m*(V+m^(-(1/8 : ℝ))) ∧
      m^(-(1/8 : ℝ)) ≤ ε/4 := by
  let m (k : ℕ) : ℝ := 2 * (k : ℝ)
  let M (k : ℕ) : ℝ := 2 * (NonadditiveForm.nextIndex k : ℝ)^2
  have ratio : Tendsto (fun k => M k / m k) atTop (𝓝 1) := by
    simpa only [M, m, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using NonadditiveForm.size_ratio
  have mask := (ratio.mul_const (B-ε)).eventually
    (Iio_mem_nhds (show 1*(B-ε) < B-ε/2 by linarith))
  have sizes : Tendsto m atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have large := ((tendsto_rpow_atTop (by norm_num : 0 < (3/8 : ℝ))).comp sizes).eventually
    (eventually_ge_atTop (8*|V| + 8*|Real.log p| + p))
  have small := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/8 : ℝ))).comp sizes).eventually
    (Iio_mem_nhds (show 0 < ε/4 by positivity))
  filter_upwards [eventually_ge_atTop 1, mask, large, small] with k hk hmask hlarge hsmall
  have hm : 0 < m k := by
    dsimp [m]
    have : 0 < k := by omega
    positivity
  change M k / m k * (B-ε) < B-ε/2 at hmask
  change 8*|V| + 8*|Real.log p| + p ≤ (m k)^(3/8 : ℝ) at hlarge
  change (m k)^(-(1/8 : ℝ)) < ε/4 at hsmall
  change M k*(B-ε) ≤ m k*(B-ε/2) ∧ _ ∧ _
  refine ⟨?_, ?_, hsmall.le⟩
  · calc M k*(B-ε) = m k * (M k / m k * (B-ε)) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hmask.le hm.le
  · have exponent : Real.sqrt (m k) * (m k)^(3/8 : ℝ) = m k * (m k)^(-(1/8 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm,
        show (1/2 + 3/8 : ℝ) = 1 + -(1/8 : ℝ) by norm_num,
        Real.rpow_add hm, Real.rpow_one]
    have overhead := (dilation_overhead p k V hk).trans
      (mul_le_mul_of_nonneg_left hlarge (Real.sqrt_nonneg (m k)))
    rw [exponent] at overhead
    change M k * _ ≤ m k * _
    change M k * _ - m k * V ≤ _ at overhead
    linarith

end Nonadditivity.NonadditiveRestriction
