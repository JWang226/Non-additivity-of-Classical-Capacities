import CapacityGap.DeterministicCatalogueCounting
import CapacityGap.DeterministicFrequency
import CapacityGap.NonadditiveRealization

/-! Coordinate and physical norm estimates for the specific deterministic catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical Matrix Kronecker Matrix.Norms.L2Operator

variable {p H : ℕ} [Fact p.Prime]

/-- The threshold `m ≥ (b_* N_{b_*})²`, with `b_* = 2 p^4096`, in half-width variables. -/
def thresholdSize (p : ℕ) := (period p (p^4096))^2

theorem width_at_threshold (big : 10^8 ≤ Real.log (p:ℝ)) (hm : thresholdSize p ≤ 2*H) :
    p^4096 ≤ halfWidth p H := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : (3:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos hp]
  exact width_eventually (by exact_mod_cast three) hm

/-- E counts exactly the physical sites that are bad or padding. -/
def E (p H : ℕ) [Fact p.Prime] (α l : ℝ) : ℕ :=
  (univ.filter (fun i => ¬sitePasses p H (Passes α l) i)).card

def G (p H : ℕ) [Fact p.Prime] (α l : ℝ) : ℕ := (univ.filter (sitePasses p H (Passes α l))).card

theorem coordinates_partition (p H : ℕ) [Fact p.Prime] (α l : ℝ) :
    G p H α l + E p H α l = 2*H := by
  simpa [G,E] using card_filter_add_card_filter_not (s := univ) (sitePasses p H (Passes α l))

set_option exponentiation.threshold 4096 in
theorem explicit_exceptional_fraction (big : 10^8 ≤ Real.log (p:ℝ))
    (hm : thresholdSize p ≤ 2*H) {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    (E p H α l : ℝ) / (2*H : ℕ) ≤ 9/(p:ℝ)^2048 := by
  let h := halfWidth p H
  let m := 2*H
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have pp' : (0:ℝ) < p := by exact_mod_cast pp
  have p3 : (3:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos pp']
  have three : 3 ≤ p := by exact_mod_cast p3
  have bw : p^4096 ≤ h := width_at_threshold big hm
  have bh : p^4096 ≤ 2*h := by omega
  have hpos : 0 < h := (pow_pos pp _).trans_le bw
  have hbad := DeterministicFrequency.bad_fraction big bh (even_two_mul h) ha hl
  have hcoord := exceptional_site_fraction p H three hpos (Passes α l) hbad
  have h4096 : ((p:ℝ)^2048)^2 = (p:ℝ)^4096 := by rw [← pow_mul]
  have hroot : (p:ℝ)^2048 ≤ Real.sqrt ((2*h : ℕ) : ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [h4096]; exact_mod_cast bh
  have shr : 8/Real.sqrt ((2*h : ℕ) : ℝ) ≤ 8/(p:ℝ)^2048 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos pp' _) hroot
  have cx : 1 ≤ count p (p^4096) :=
    (Nat.one_le_pow _ _ (by decide)).trans (count_lower p three _)
  have per : p^2048 ≤ period p (p^4096) := by
    have base : p^2048 ≤ p^4096 := Nat.pow_le_pow_right pp (by decide : 2048 ≤ 4096)
    have hh := Nat.mul_le_mul_left (2*p^4096) cx
    dsimp [period]
    rw [Nat.mul_one] at hh
    omega
  have hsm : p^2048 ≤ m.sqrt := per.trans (Nat.le_sqrt'.2 hm)
  have hprod := (Nat.mul_le_mul_left m.sqrt hsm).trans (Nat.sqrt_le m)
  have hprod' : (m.sqrt : ℝ)*(p:ℝ)^2048 ≤ (m:ℝ) := by exact_mod_cast hprod
  have mpos : (0:ℝ) < m := by
    have : 0 < m := (pow_pos pp 2048).trans_le (hsm.trans (Nat.sqrt_le_self m))
    exact_mod_cast this
  have other : (m.sqrt : ℝ)/(m:ℝ) ≤ 1/(p:ℝ)^2048 := by
    rw [div_le_div_iff₀ mpos (pow_pos pp' _), one_mul]
    exact hprod'
  exact hcoord.trans ((add_le_add shr other).trans_eq (by ring))

/-- Every Weyl realization of a passing form has the required physical doubled norm. -/
theorem passing_doubled_norm {b : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (J : RandomForm.UpperPairs (Fin b) → ZMod p)
    (X : CoreTensor.Representation (ChartCore.matrix J).toBilin' d) (two : (2:ZMod p) ≠ 0)
    {α l : ℝ} (ok : Passes α l J) :
    ‖∑ v, ((α : ℂ) ^ (univ.filter (fun i => v i ≠ 0)).card) •
      ((X.W v) ⊗ₖ (X.W v)ᴴ)‖ ≤ threshold p b α := by
  rw [RandomMoment.doubled_norm_eq_regular J X.W two X.zero _ X.adjoint X.trace]
  · exact ok.1
  · intro v w
    simpa only [PhysicalWeyl.alternating_eq] using X.mul v w

end Nonadditivity.DeterministicCatalogue
