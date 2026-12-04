import CapacityGap.QualitativeParameters
import CapacityGap.DeterministicEntropyTrial
import CapacityGap.IntegratedRecovery
import CapacityGap.MemoryBudget
import CapacityGap.CurrentWeightedForm
import CapacityGap.WeightedRegularMask
import CapacityGap.CatalogueWideRowQuery

/-! The heterogeneous Fourier record obeys the list-recovery row lower bound,
including its exact finite-dimensional counting penalty. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset LocalChart RegularMasks IntegratedRecovery SchurRectangle
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {p m n B : ℕ} [Fact p.Prime]

def currentPerBlock (p m B : ℕ) : ℝ :=
  0.424*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p)

private theorem wide_per_mask (A : Fin n → RecoveryFrame p m) (hm : 0 < m)
    (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L) (hB : 0 < B)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J B) (R : Assignment A) (packed : R.Packed Q.root)
    (b c : Fin (n*m) → Bool) :
    let t := 15/Real.log (p:ℝ)
    let reg := currentRegularBlocks A t b c
    0.424*Entropy.shannon (R b c).prob -
      (n*currentPerBlock p m B + regᶜ.card*(0.424*m*Real.log p)) -
      1.07*t*Q.theta*(∑ j, ∑ i, (R b c).error j i) ≤ (R b c).information := by
  intro t reg
  let added j := (positions (color A b c j) 1).card
  have hL : 0 < Real.log (p:ℝ) := by rw [← Q.L_eq]; linarith only [big]
  have ht : 0 < t := div_pos (by norm_num) hL
  have shape (j : Fin n) (hj : j ∈ reg) :
      0.47*(m:ℝ) ≤ q A b c j ∧ (added j : ℝ) ≤ 0.501*t*m := (mem_filter.mp hj).2
  have positive (j : Fin n) (hj : j ∈ reg) : 0 < q A b c j := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 0.47*(m:ℝ)) (shape j hj).1)
  have bound (j : Fin n) : added j ≤ m :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have ratio (j : Fin n) (hj : j∈reg) : (added j : ℝ) ≤ 1.07*t*q A b c j := by
    linarith only [(shape j hj).2, mul_le_mul_of_nonneg_left (shape j hj).1 ht.le]
  have recovers (j : Fin n) (hj : j∈reg) :
      NonadditiveList.WeightedRecovers (fun i x => parity A b c j i x) p B := by
    have cols : (added j:ℝ)*Real.log p ≤ 7.515*m := by
      have bd := mul_le_mul_of_nonneg_right (shape j hj).2 hL.le
      have eq : 0.501*t*m*Real.log p = 7.515*m := by dsimp [t]; field_simp; ring
      rw [eq] at bd
      exact bd
    exact lists j (color A b c j) (shape j hj).1 cols (invertible A b c j)
  have cap : 1 ≤ Q.root := by
    rw [Q.root_eq]
    exact_mod_cast Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos
  have theta : Q.theta = Real.log p-Real.log Q.root := by
    rw [Q.theta_eq,Real.log_div (by exact_mod_cast (Fact.out : p.Prime).ne_zero) (by linarith only [cap])]
  rw [theta]
  exact SMRows.wide_block_information (Q.L_eq ▸ big) hB Q.root cap (Q.L_eq ▸ Q.log_root)
    added (q A b c) reg positive bound ratio ht.le (R b c).prob (R b c).prob_nonneg
    (R b c).unitMass (R b c).density (coordinate A b c) (separates A b c)
    (fun j i x => parity A b c j i x) (R b c).effect
    (fun j i y => ((packed b c).1 j i y).1) (fun j i y => ((packed b c).1 j i y).2)
    (fun j _ => (packed b c).2 j) recovers

/-- The finite normalized record lower bound. Every block incurs the
logarithmic overhead, while an irregular block can additionally lose its
entire entropy. The error coefficient is 1.07t times the log ratio of the alphabet to the packing bound. -/
theorem wide_record_lower (A : Fin n → RecoveryFrame p m) (hm : 0 < m) (hn : 0 < n)
    (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L) (hB : 0 < B)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J B) (R : Assignment A) (packed : R.Packed Q.root) :
    let t := 15/Real.log (p:ℝ)
    let frac := joint Q.l t (fun b c : Fin (n*m) → Bool =>
      ((currentRegularBlocks A t b c)ᶜ.card : ℝ))/(n:ℝ)
    0.424*R.wordRate Q.l t -
      (currentPerBlock p m B/m + frac*(0.424*Real.log p)) -
      1.07*t*Q.theta*R.errorRate Q.l t ≤ R.infoRate Q.l t := by
  intro t frac
  let L := Real.log (p:ℝ)
  let D (b c : Fin (n*m) → Bool) : ℝ := (currentRegularBlocks A t b c)ᶜ.card
  let W (b c) := Entropy.shannon (R b c).prob
  let I (b c) := (R b c).information
  let E (b c) := ∑ j, ∑ i, (R b c).error j i
  have point (b c) : 0.424*W b c ≤ I b c + (n*currentPerBlock p m B) +
      (0.424*m*L)*D b c + (1.07*t*Q.theta)*E b c := by
    have h := wide_per_mask A hm Q big hB lists R packed b c
    change 0.424*W b c - (n*currentPerBlock p m B + D b c*(0.424*m*L)) -
      1.07*t*Q.theta*E b c ≤ I b c at h
    linarith only [h]
  have hl : Q.l ∈ Set.Icc 0 1 := ⟨by linarith only [Q.retention_lo], by linarith only [Q.retention_hi]⟩
  have lp : 0 < L := by dsimp [L]; rw [← Q.L_eq]; linarith only [big]
  have ht : t ∈ Set.Icc 0 1 := ⟨div_nonneg (by norm_num) lp.le, (div_le_iff₀ lp).2 (by
    dsimp [L]; rw [← Q.L_eq]; linarith only [big])⟩
  have avg : joint Q.l t (fun b c => 0.424*W b c) ≤
      joint Q.l t (fun b c => I b c + (n*currentPerBlock p m B) +
        (0.424*m*L)*D b c + (1.07*t*Q.theta)*E b c) :=
    MemoryBudget.mean_le hl fun b => MemoryBudget.mean_le ht (point b)
  rw [joint_scale, joint_add, joint_add, joint_add, joint_const, joint_scale, joint_scale] at avg
  have pn := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have pm := (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  change 0.424*(joint Q.l t W / ((n*m:ℕ):ℝ)) -
    (currentPerBlock p m B/m + joint Q.l t D/n*(0.424*L)) -
    1.07*t*Q.theta*(joint Q.l t E / ((n*m:ℕ):ℝ)) ≤ joint Q.l t I / ((n*m:ℕ):ℝ)
  push_cast
  apply (mul_le_mul_iff_of_pos_right (mul_pos pn pm)).mp
  field_simp [pn.ne', pm.ne']
  linarith only [avg]

end Nonadditivity.DeterministicEntropy.Physical
