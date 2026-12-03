import CapacityGap.RandomMoment
import CapacityGap.NonadditiveMeanRadicalProbability
import CapacityGap.NonadditiveListProbability
import CapacityGap.NonadditiveFormTypical

/-! Finite counting bounds for the three tests on individual catalogue blocks.
The norm test is on the doubled operator, before taking an input expectation. -/
noncomputable section
namespace Nonadditivity.DeterministicFrequency

open Finset RandomForm
open scoped Classical Matrix.Norms.L2Operator

abbrev Forms (p b : ℕ) := UpperPairs (Fin b) → ZMod p

/-- The local norm threshold, written with a square root to cover even sizes directly. -/
def threshold (p b : ℕ) (α : ℝ) : ℝ :=
  Real.exp ((b : ℝ) ^ (7 / 8 : ℝ)) * Real.sqrt (1 + ((p : ℝ) - 1) * α^2)^b

/-- The finite trace bound applied with an integer moment order of size b^(1/4). -/
theorem norm_fraction {p b : ℕ} [Fact p.Prime] (hb : p^4096 ≤ b)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (((univ.filter (fun J : Forms p b =>
      threshold p b α ≤ ‖RandomMoment.radialOperator J α‖)).card : ℝ) /
      Fintype.card (Forms p b)) ≤ ((p : ℝ)^(2*b))⁻¹ := by
  have pp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have ppos : (0 : ℝ) < p := by linarith
  have bb : (p : ℝ)^4096 ≤ b := by exact_mod_cast hb
  have bpos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) bb
  let a := (b : ℝ) ^ (1 / 8 : ℝ)
  have a8 : a^8 = b := by
    dsimp [a]; rw [← Real.rpow_mul_natCast bpos.le]; norm_num
  have a7 : a^7 = (b : ℝ) ^ (7 / 8 : ℝ) := by
    dsimp [a]; rw [← Real.rpow_mul_natCast bpos.le]; norm_num
  have pa : (p : ℝ)^512 ≤ a := by
    change _ ≤ (b : ℝ) ^ (1 / 8 : ℝ)
    calc
      _ = ((p : ℝ)^4096) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast_mul ppos.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) bb (by norm_num)
  have p3 : (p : ℝ)^3 ≤ a :=
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p) (by decide : 3 ≤ 512)).trans pa
  have a2 : 2 ≤ a := by
    have := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) pp 3).trans p3
    norm_num at this
    linarith
  have la : 4 * Real.log (p : ℝ) ≤ a := by
    have hp2 : (4:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [sq_nonneg ((p:ℝ)-2),pp]
    have hx := mul_le_mul_of_nonneg_right hp2 ppos.le
    linarith only [Real.log_le_sub_one_of_pos ppos, p3, show (p:ℝ)^2*p=p^3 by ring,hx]
  let q := ⌈a^2⌉₊
  have qlo : a^2 ≤ q := Nat.le_ceil _
  have qhi : (q : ℝ) ≤ 2*a^2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg a)
    change (⌈a^2⌉₊ : ℝ) ≤ _
    nlinarith only [this, sq_nonneg (a-2), a2]
  have count : ((2*q)*(2*q) : ℕ) ≤ b := by
    have A : 16 ≤ a^4 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) a2 4
      norm_num at this
      exact this
    have B := mul_le_mul_of_nonneg_right A (pow_nonneg (by linarith : 0 ≤ a) 4)
    have Q := pow_le_pow_left₀ (Nat.cast_nonneg q : (0:ℝ) ≤ q) qhi 2
    have h : (2*(q:ℝ))*(2*q) ≤ b := by rw [← a8]; nlinarith only [B,Q]
    exact_mod_cast h
  have gain : 4*(b:ℝ)*Real.log p ≤ (2*(q:ℝ))*((b:ℝ)^(7/8:ℝ)) := by
    rw [← a7, ← a8]
    have A := mul_le_mul_of_nonneg_left la (pow_nonneg (by linarith : 0 ≤ a) 8)
    have B := mul_le_mul_of_nonneg_right qlo (pow_nonneg (by linarith : 0 ≤ a) 7)
    nlinarith only [A,B, mul_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q) (pow_nonneg (by linarith : 0 ≤ a) 7)]
  let D := 1 + ((p : ℝ) - 1) * α^2
  have dpos : 0 < D := by
    dsimp [D]
    linarith only [mul_nonneg (by linarith : 0 ≤ (p:ℝ)-1) (sq_nonneg α)]
  have T : 0 < threshold p b α := mul_pos (Real.exp_pos _) (pow_pos (Real.sqrt_pos.2 dpos) _)
  apply (RandomMoment.fraction_large_regular_norm b q α _ hα.1 hα.2 T).trans
  change _ / (Real.exp _ * (Real.sqrt D)^b)^(2*q) ≤ _
  rw [mul_pow]
  have cancel : ((Real.sqrt D)^b)^(2*q) = D^(q*b) := by
    rw [← pow_mul, show b*(2*q) = 2*(q*b) by ring, pow_mul, Real.sq_sqrt dpos.le]
  rw [cancel, ← Real.exp_nat_mul]
  apply (div_le_iff₀ (mul_pos (Real.exp_pos _) (pow_pos dpos _))).2
  change (p : ℝ)^b * ((p:ℝ)^_ * D^_) ≤ _
  conv_lhs => rw [← mul_assoc]
  conv_rhs => rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg dpos.le _)
  rw [← pow_add, ← div_eq_inv_mul, le_div_iff₀ (pow_pos ppos _), ← pow_add]
  have power : b + (2*q)*(2*q) + 2*b ≤ 4*b := by omega
  calc
    _ ≤ (p : ℝ)^(4*b) := pow_le_pow_right₀ (by linarith) power
    _ = Real.exp ((4:ℝ)*b*Real.log p) := by
      rw [show (4:ℝ)*b = ((4*b:ℕ):ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log ppos]
    _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith only [gain])

private theorem inv_two_pow_le {b : ℕ} (hb : 0 < b) :
    ((2 : ℝ)^b)⁻¹ ≤ (b : ℝ)⁻¹ := by
  have bound := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) b
  norm_num at bound
  exact inv_anti₀ (by exact_mod_cast hb) (by linarith)

/-- A catalogue entry is usable when the strong Weyl norm, mean nullity, and
residual list estimates all hold. Singularity is excluded by catalogue membership. -/
def Passes {p b : ℕ} [Fact p.Prime] (α l : ℝ) (J : Forms p b) : Prop :=
  ‖RandomMoment.radialOperator J α‖ ≤ threshold p b α ∧
  NonadditiveMeanRadicalProbability.meanRadical J l ≤ Real.sqrt b ∧
  NonadditiveList.OnForm J (NonadditiveList.wordCutoff p)

set_option exponentiation.threshold 4096 in
/-- Count exceptions among nonsingular blocks, as required when every such matrix
is included exactly once. The uniform principal-minor estimate already in Lean
gives a stronger numerator than the mean-nullity bound in the manuscript. -/
theorem bad_fraction {p b : ℕ} [Fact p.Prime] (big : 10^8 ≤ Real.log (p : ℝ))
    (hb : p^4096 ≤ b) (even : Even b) {α l : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    let N := (ChartCore.singular (ZMod p) b)ᶜ
    (((N.filter (fun J => ¬Passes α l J)).card : ℝ) / N.card) ≤ 8 / Real.sqrt b := by
  classical
  let N := (ChartCore.singular (ZMod p) b)ᶜ
  let A := univ.filter (fun J : Forms p b => threshold p b α ≤ ‖RandomMoment.radialOperator J α‖)
  let B := (NonadditiveMeanRadicalProbability.good p b l)ᶜ
  let C := NonadditiveList.exceptional p b
  let total : ℝ := Fintype.card (Forms p b)
  have totalpos : 0 < total := by dsimp [total]; positivity
  have ppos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : 10^8 ≤ (p:ℝ) := by linarith [Real.log_le_sub_one_of_pos ppos]
  have pnat : 10^8 ≤ p := by exact_mod_cast huge
  have large : 400 ≤ b := by
    have := Nat.pow_le_pow_right (Nat.Prime.pos (Fact.out : p.Prime)) (by decide : 1 ≤ 4096)
    simp only [pow_one] at this
    exact (show 400 ≤ p from le_trans (by decide : 400 ≤ 10^8) pnat).trans (this.trans hb)
  have bpos : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have invb := inv_two_pow_le (show 0 < b by omega)
  have aFrac : (A.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    apply (norm_fraction hb hα).trans
    apply le_trans _ invb
    exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : (2:ℝ) ≤ p) b).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have two := NonadditiveForm.two_ne_zero (p := p) (by linarith only [big] : 2000 ≤ Real.log (p:ℝ))
  have bFrac : (B.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    let k := b.sqrt/2
    have hlarge : 20 ≤ b.sqrt := Nat.le_sqrt'.2 large
    have hk : 10 ≤ k := by dsimp [k]; omega
    have hroot : b.sqrt+1 ≤ 2*k+2 := by dsimp [k]; omega
    have bound : b ≤ 5*(k^2) := by
      apply (Nat.lt_succ_sqrt' b).le.trans ((Nat.pow_le_pow_left hroot 2).trans ?_)
      nlinarith only [Nat.mul_le_mul_right k hk, hk]
    apply (NonadditiveMeanRadicalProbability.geometric_bound p b two large hl).trans
    apply le_trans _ invb
    have base : 32768/(p:ℝ) ≤ ((2:ℝ)^5)⁻¹ := by
      apply (div_le_iff₀ ppos).2
      norm_num
      linarith only [huge]
    calc
      _ ≤ (((2:ℝ)^5)⁻¹)^(k^2) := pow_le_pow_left₀ (by positivity) base _
      _ = ((2:ℝ)^(5*(k^2)))⁻¹ := by rw [inv_pow, pow_mul]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) bound)
  have cFrac : (C.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    apply (NonadditiveList.exceptional_fraction p b big).trans
    apply le_trans _ invb
    rw [show -10*(b:ℝ) = -((b:ℝ)*10) by ring, Real.exp_neg, Real.exp_nat_mul,
      ← div_eq_mul_inv, ← div_pow, ← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_iff₀ (Real.exp_pos 10)).2
    linarith only [Real.add_one_le_exp (10:ℝ)]
  let bad := N.filter (fun J => ¬Passes α l J)
  have sub : bad ⊆ (A ∪ B) ∪ C := by
    intro J h
    have no := (mem_filter.mp h).2
    by_contra miss
    simp only [mem_union,not_or] at miss
    apply no
    refine ⟨le_of_not_ge (fun hn => miss.1.1 (mem_filter.mpr ⟨mem_univ _,hn⟩)), ?_, ?_⟩
    · exact NonadditiveMeanRadicalProbability.mem_good.mp (not_not.mp (fun ng => miss.1.2 (mem_compl.mpr ng)))
    · by_contra fail
      exact miss.2 (mem_filter.mpr ⟨mem_univ _,fail⟩)
  have bound : bad.card ≤ A.card + B.card + C.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A B) _))
  have sumFrac : (bad.card:ℝ)/total ≤ 3*(b:ℝ)⁻¹ := by
    have H := div_le_div_of_nonneg_right (Nat.cast_le.mpr bound : (bad.card:ℝ) ≤ _) totalpos.le
    push_cast at H
    rw [add_div,add_div] at H
    linarith only [H,aFrac,bFrac,cFrac]
  have nons : 1/2 ≤ (N.card:ℝ)/total := by
    have singular := NonadditiveForm.singular_fraction (show 0 < b by omega) even two
    have phalf : (p:ℝ)/((p:ℝ)^2-1) ≤ 1/2 := by
      apply (div_le_iff₀ (by nlinarith only [sq_nonneg ((p:ℝ)-2),huge])).2
      nlinarith only [sq_nonneg ((p:ℝ)-2),huge]
    have H := singular.trans phalf
    change _ / total ≤ _ at H
    simp only [N,card_compl,Nat.cast_sub (card_le_univ _)]
    change 1/2 ≤ (total-_) / total
    rw [sub_div,div_self totalpos.ne']
    linarith
  have half := (le_div_iff₀ totalpos).mp nons
  have Npos : 0 < (N.card:ℝ) := by linarith
  change (bad.card:ℝ) / N.card ≤ _
  apply le_trans _ (show 6*(b:ℝ)⁻¹ ≤ 8 / Real.sqrt b from ?_)
  · apply (div_le_iff₀ Npos).2
    have H := (div_le_iff₀ totalpos).mp sumFrac
    have K := mul_le_mul_of_nonneg_left half (by positivity : (0:ℝ) ≤ 6*(b:ℝ)⁻¹)
    linarith only [K,H]
  · have sqrtB : Real.sqrt b ≤ b := by
      apply (Real.sqrt_le_iff).2
      have one : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      exact ⟨bpos.le, by simpa [pow_two] using mul_le_mul_of_nonneg_right one bpos.le⟩
    rw [div_eq_mul_inv]
    have := inv_anti₀ (Real.sqrt_pos.2 bpos) sqrtB
    nlinarith only [this, inv_pos.mpr (Real.sqrt_pos.2 bpos)]

end Nonadditivity.DeterministicFrequency
