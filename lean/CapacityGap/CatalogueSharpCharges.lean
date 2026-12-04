import CapacityGap.CatalogueWideWidths
import QIT.Information.Entropy.Entropy

/-! Absorb the norm errors and all exceptional input dimensions in the
same finite bound. The good and exceptional site counts partition the input. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Subtracting the separately optimized rates from the Bell rate leaves
at least half the homogeneous shortfall at every specified block width. -/
theorem sharp_catalogue_charge {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (width : 2*sharpHalfWidth p ≤ b) {m E R good rate : ℝ}
    (hm : 0 ≤ m) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (fraction : E ≤ (9/Real.sqrt b)*m)
    (passing : good ≤ (m-E)*(R + 2*(4*QIT.log2 p/Real.sqrt b)-sharpShortfall p))
    (allSites : rate ≤ good+2*E*QIT.log2 p) :
    rate+m*sharpShortfall p/2 ≤ m*R := by
  let s := sharpShortfall p
  let L := QIT.log2 p
  let a := Real.sqrt (b:ℝ)
  have l2 := Real.log_pos one_lt_two
  have sPos : 0 < s := wide_shortfall_pos big
  have sp : s ≤ 1 := wide_shortfall_le_one big
  have L1 : 1 ≤ L := by
    change 1 ≤ Real.log (p:ℝ)/Real.log 2
    rw [le_div_iff₀ l2]
    linarith only [big,Real.log_two_lt_d9]
  have aPos : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr
    (lt_of_lt_of_le (by decide : 0<400) (wide_width_scale big width).2.2))
  have profile := (div_le_iff₀ sPos).mp (sharp_width_lower width)
  change 128*Real.log p ≤ a*s at profile
  have charge : 35*L/a ≤ s/2 := by
    rw [div_le_iff₀ aPos]
    change 35*(Real.log p/Real.log 2) ≤ _
    rw [←mul_div_assoc,div_le_iff₀ l2]
    have fit : 35 ≤ (64:ℝ)*Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right fit (le_trans (by norm_num : (0:ℝ)≤336) big),
      mul_le_mul_of_nonneg_right profile l2.le]
  have exceptional : E*(s+2*L) ≤ m*(27*L/a) := by
    calc
      _ ≤ E*(3*L) := mul_le_mul_of_nonneg_left (by linarith only [sp,L1]) hE
      _ ≤ (9/a*m)*(3*L) := mul_le_mul_of_nonneg_right fraction (by linarith only [L1])
      _ = _ := by ring
  have errNonneg : 0 ≤ 4*L/a := div_nonneg (by linarith only [L1]) aPos.le
  change good ≤ (m-E)*(R+2*(4*L/a)-s) at passing
  change rate ≤ good+2*E*L at allSites
  change rate+m*s/2 ≤ m*R
  have missing := mul_nonneg hE errNonneg
  have total := mul_le_mul_of_nonneg_left charge hm
  simp only [div_eq_mul_inv] at passing exceptional missing total
  nlinarith only [allSites,passing,exceptional,mul_nonneg hE hR,missing,total]

end Nonadditivity.DeterministicCatalogue
