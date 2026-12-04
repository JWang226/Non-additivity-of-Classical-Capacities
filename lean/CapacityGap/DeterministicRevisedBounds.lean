import CapacityGap.DeterministicCatalogueKept
import CapacityGap.DeterministicRevisedFrequency

/-! The starting physical block width is the least even integer exceeding `p^128`.
The schedule and the catalogue itself are the original public ones. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]

def revisedThresholdSize (p : ℕ) : ℕ := (period p ((p^128+1)/2))^2

theorem halfWidth_at_revised_threshold (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : revisedThresholdSize p ≤ 2*H) : (p^128+1)/2 ≤ halfWidth p H := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : (3:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos hp]
  exact width_eventually (by exact_mod_cast three) hm

theorem width_at_revised_threshold (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : revisedThresholdSize p ≤ 2*H) : p^128 ≤ 2*halfWidth p H := by
  have := halfWidth_at_revised_threshold big hm
  omega

theorem wide_at_revised_threshold (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : revisedThresholdSize p ≤ 2*H) : 1 < halfWidth p H := by
  have hw := width_at_revised_threshold big hm
  have htwo := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 128
  have hp : 3 ≤ p^128 := (by decide : 3 ≤ 2^128).trans htwo
  omega

set_option exponentiation.threshold 4096 in
theorem revised_exceptional_fraction (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : revisedThresholdSize p ≤ 2*H) {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    (E p H α l : ℝ) / (2*H : ℕ) ≤ 9/(p:ℝ)^64 := by
  let h := halfWidth p H
  let m := 2*H
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have pp' : (0:ℝ) < p := by exact_mod_cast pp
  have p3 : (3:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos pp']
  have three : 3 ≤ p := by exact_mod_cast p3
  have bw : (p^128+1)/2 ≤ h := halfWidth_at_revised_threshold big hm
  have bh : p^128 ≤ 2*h := by omega
  have hpos : 0 < h := by have := pow_pos pp 128; omega
  have hbad := DeterministicFrequency.bad_fraction_of_width big bh (even_two_mul h) ha hl
  have hcoord := exceptional_site_fraction p H three hpos (Passes α l) hbad
  have hsquare : ((p:ℝ)^64)^2 = (p:ℝ)^128 := by rw [← pow_mul]
  have hroot : (p:ℝ)^64 ≤ Real.sqrt ((2*h : ℕ) : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [hsquare]; exact_mod_cast bh
  have shr : 8/Real.sqrt ((2*h : ℕ) : ℝ) ≤ 8/(p:ℝ)^64 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos pp' _) hroot
  have cx : 1 ≤ count p ((p^128+1)/2) :=
    (Nat.one_le_pow _ _ (by decide)).trans (count_lower p three _)
  have per : p^64 ≤ period p ((p^128+1)/2) := by
    have base : p^64 ≤ p^128 := Nat.pow_le_pow_right pp (by decide : 64 ≤ 128)
    have hh := Nat.mul_le_mul_left (2*((p^128+1)/2)) cx
    dsimp [period]
    rw [Nat.mul_one] at hh
    omega
  have hsm : p^64 ≤ m.sqrt := per.trans (Nat.le_sqrt'.2 hm)
  have hprod := (Nat.mul_le_mul_left m.sqrt hsm).trans (Nat.sqrt_le m)
  have hprod' : (m.sqrt : ℝ)*(p:ℝ)^64 ≤ (m:ℝ) := by exact_mod_cast hprod
  have mpos : (0:ℝ) < m := by
    have : 0 < m := (pow_pos pp 64).trans_le (hsm.trans (Nat.sqrt_le_self m))
    exact_mod_cast this
  have other : (m.sqrt : ℝ)/(m:ℝ) ≤ 1/(p:ℝ)^64 := by
    rw [div_le_div_iff₀ mpos (pow_pos pp' _), one_mul]
    exact hprod'
  exact hcoord.trans ((add_le_add shr other).trans_eq (by ring))

theorem size_positive_at_revised_threshold (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : revisedThresholdSize p ≤ 2*H) : 0 < 2*H := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : (3:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos hp]
  have wide := wide_at_revised_threshold big hm
  have countPos := (pow_pos (by decide : 0 < 2) _).trans_le
    (count_lower p (by exact_mod_cast three) (halfWidth p H))
  exact (Nat.mul_pos (by omega : 0 < 2*halfWidth p H) countPos).trans_le
    ((width_fits p H).trans (Nat.sqrt_le_self _))

theorem revised_good_positive (big : 10^8 ≤ Real.log (p:ℝ)) (hm : revisedThresholdSize p ≤ 2*H)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    0 < G p H α l := by
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : (10:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos pp]
  have count := revised_exceptional_fraction big hm ha hl
  by_contra! empty
  have part := coordinates_partition p H α l
  have allExceptional : E p H α l = 2*H := by omega
  have nonzero := (size_positive_at_revised_threshold big hm).ne'
  rw [allExceptional, div_self (by exact_mod_cast nonzero)] at count
  have bound := (le_div_iff₀ (pow_pos pp 64)).mp count
  have power : (p:ℝ) ≤ (p:ℝ)^64 := le_self_pow₀ (by linarith) (by decide)
  linarith only [huge, bound, power]

end Nonadditivity.DeterministicCatalogue
