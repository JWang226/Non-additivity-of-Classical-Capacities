import CapacityGap.CatalogueSharpParameters

noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- The defining lower bound on the square root of the selected width. -/
theorem sharp_width_lower {p b : ℕ} (hb : 2*sharpHalfWidth p ≤ b) :
    128*Real.log p / sharpShortfall p ≤ Real.sqrt b := by
  apply Real.le_sqrt_of_sq_le
  have h := Nat.le_ceil ((128*Real.log p/sharpShortfall p)^2/2)
  have h' : 2*(sharpHalfWidth p:ℝ) ≤ b := by exact_mod_cast hb
  dsimp only [sharpHalfWidth] at h'
  linarith only [h,h']

/-- Periods are monotone because a catalogue at a larger width has at least as many entries. -/
theorem catalogue_period_mono {p : ℕ} (hp : 3 ≤ p) : Monotone (period p) := by
  have step (h : ℕ) : count p h ≤ count p (h+1) := by
    rw [count]
    have fac : 1 ≤ p^(2*h+1)-1 := by
      have := le_self_pow₀ (by omega : 1 ≤ p) (by omega : 2*h+1 ≠ 0)
      omega
    exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans
      (Nat.le_mul_of_pos_right _ fac)
  intro i j h
  exact Nat.mul_le_mul (by omega : 2*i ≤ 2*j) (monotone_nat_of_le_succ step h)

end Nonadditivity.DeterministicCatalogue
