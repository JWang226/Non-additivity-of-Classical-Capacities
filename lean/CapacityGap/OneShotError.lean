import CapacityGap.OneShotParameters
import CapacityGap.OneShotConcentration

/-! Typical and exceptional masks together give the maximal-error exponent
for the field code. The exponent is uniform in the channel size at fixed prime. -/
noncomputable section
namespace Nonadditivity.OneShot
open Finset OneShotParameters
open scoped Classical

theorem code_error_bound {p m : ℕ} [Fact p.Prime] (q : QualitativeParameters.Bounds p)
    (big : 10^8 ≤ Real.log (p:ℝ)) :
    let W := QIT.log2 ((p:ℝ)/Nat.sqrt p)
    let g := 1/(2*(p:ℝ)^12)
    let j := dimension p m q.l W g
    (∑ b : Fin m → Bool, BellReadout.maskMass q.l b *
      min 1 (((p^j-1 : ℕ):ℝ) * ((Nat.sqrt p:ℝ)/p)^(retained b))) ≤
      Real.exp (-(m:ℝ)*g^2/(8*W^2)) + (2:ℝ)^(-(m:ℝ)*g/4) := by
  intro W g j
  let a := g/(4*W)
  let small := (2:ℝ)^(-(m:ℝ)*g/4)
  have hparam := catalogue_parameters q big
  have hW : 0 < W := hparam.1
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hg : 0 < g := by dsimp [g]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have lo : 0 ≤ q.l := by linarith only [q.retention_lo]
  have hi : q.l ≤ 1 := by linarith only [q.retention_hi]
  have mass0 (b : Fin m → Bool) : 0 ≤ BellReadout.maskMass q.l b :=
    prod_nonneg (fun _ _ => by split <;> linarith)
  have total : ∑ b : Fin m → Bool, BellReadout.maskMass q.l b = 1 := by
    unfold BellReadout.maskMass
    rw [← Fintype.prod_sum (fun (_ : Fin m) (bit : Bool) => if bit then q.l else 1-q.l)]
    simp
  have small0 : 0 ≤ small := (Real.rpow_pos_of_pos (by norm_num) _).le
  have each (b : Fin m → Bool) :
      BellReadout.maskMass q.l b * min 1 (((p^j-1:ℕ):ℝ)*((Nat.sqrt p:ℝ)/p)^(retained b)) ≤
        (if (retained b:ℝ) < m*(q.l-a) then BellReadout.maskMass q.l b else 0) +
          BellReadout.maskMass q.l b * small := by
    split_ifs with low
    · exact le_add_of_le_of_nonneg
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) (mass0 b)).trans_eq (mul_one _))
        (mul_nonneg (mass0 b) small0)
    · rw [zero_add]
      apply mul_le_mul_of_nonneg_left _ (mass0 b)
      exact (min_le_right _ _).trans (typical_collisions p (Nat.sqrt p) m (retained b)
        (Fact.out : p.Prime).two_le (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos)
        q.l W g rfl hW hparam.2 (le_of_not_gt low))
  have bound := sum_le_sum (s := univ) (fun b _ => each b)
  rw [sum_add_distrib, ← sum_mul, total, one_mul] at bound
  apply bound.trans
  refine add_le_add ?_ (le_refl small)
  apply (mask_lower_tail (m := m) lo hi ha).trans_eq
  congr 1
  dsimp [a]
  field_simp
  ring

/-- A single strictly positive exponential rate works for all widths m.
The real-power term is written in base two in the manuscript. -/
theorem error_exponential {g W : ℝ} (hg : 0 < g) (hW : 0 < W) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ,
      Real.exp (-(m:ℝ)*g^2/(8*W^2)) + (2:ℝ)^(-(m:ℝ)*g/4) ≤
        2 * Real.exp (-(m:ℝ)*c) := by
  let c₁ := g^2/(8*W^2)
  let c₂ := Real.log 2*g/4
  have h₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have h₂ : 0 < c₂ := by dsimp [c₂]; positivity
  refine ⟨min c₁ c₂, lt_min h₁ h₂, fun m => ?_⟩
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have cut₁ := mul_le_mul_of_nonneg_left (min_le_left c₁ c₂) hm
  have cut₂ := mul_le_mul_of_nonneg_left (min_le_right c₁ c₂) hm
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), two_mul]
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  · calc
      _ = -((m:ℝ)*c₁) := by dsimp [c₁]; ring
      _ ≤ _ := (neg_le_neg cut₁).trans_eq (by ring)
  · calc
      _ = -((m:ℝ)*c₂) := by dsimp [c₂]; ring
      _ ≤ _ := (neg_le_neg cut₂).trans_eq (by ring)

end Nonadditivity.OneShot
