import CapacityGap.CatalogueSharpWidths
import CapacityGap.QualitativeWideParameters

/-! Explicit comparison between the two cutoffs and entropy margins in Theorem S16. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

/-- Powers of ℓ grow at most as exp((ℓ−336)/2) after normalization
at the endpoint. This avoids estimating the derivative of a logarithm. -/
private theorem monomial {ℓ c : ℝ} (n : ℕ) (degree : (n:ℝ) ≤ 168) (hℓ : 336 ≤ ℓ)
    (base : c*336^n ≤ Real.exp 168) : c*ℓ^n ≤ Real.exp (ℓ/2) := by
  let a := (ℓ-336)/336
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have r : ℓ/336 ≤ Real.exp a := by
    calc
      _ = a+1 := by dsimp [a]; ring
      _ ≤ _ := Real.add_one_le_exp a
  have gr := pow_le_pow_left₀ (by positivity : 0 ≤ ℓ/336) r n
  rw [←Real.exp_nat_mul] at gr
  have growth : (ℓ/336)^n ≤ Real.exp ((ℓ-336)/2) := by
    apply gr.trans (Real.exp_le_exp.mpr ?_)
    have h := mul_le_mul_of_nonneg_right degree ha
    dsimp only [a] at h ⊢
    linarith only [h]
  calc
    c*ℓ^n = (c*336^n)*(ℓ/336)^n := by rw [div_pow]; field_simp
    _ ≤ Real.exp 168 * Real.exp ((ℓ-336)/2) :=
      mul_le_mul base growth (pow_nonneg (by positivity) _) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

private theorem exp168 : (2.718:ℝ)^168 ≤ Real.exp 168 := by
  have h := pow_le_pow_left₀ (by norm_num : 0≤(2.718:ℝ))
    (show 2.718 ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) 168
  rw [←Real.exp_nat_mul] at h
  simpa only [mul_one,Nat.cast_ofNat] using h

/-- Comparison with the exponential at the true endpoint ℓ=336. -/
theorem wide_sqrt_dominates_log {p : ℝ} (hp : 0 < p) (big : 336 ≤ Real.log p) :
    (Real.log p)^20 ≤ Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_one_div]
  simpa only [one_mul] using monomial (c:=1) 20 (by norm_num) big
    ((by norm_num : (1:ℝ)*336^20 ≤ 2.718^168).trans exp168)

private theorem width_monomial {p : ℝ} (hp : 0 < p) (big : 336 ≤ Real.log p) :
    128*Real.log p*(10^6*Real.log p)^8 ≤ Real.sqrt p := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, mul_one_div]
  have h := monomial (ℓ:=Real.log p) (c:=128*(10^6:ℝ)^8) 9 (by norm_num) big
    ((by norm_num : 128*(10^6:ℝ)^8*336^9 ≤ 2.718^168).trans exp168)
  convert h using 1; ring

/-- The quantitative comparison in S4 yields a margin of 128 ln p/p. -/
theorem wide_shortfall_scale {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    128*Real.log (p:ℝ)/(p:ℝ) ≤ sharpShortfall p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0 < Real.log (p:ℝ) := by linarith
  have root := Real.sqrt_pos.mpr hp
  have den : 0 < Real.sqrt p * (10^6*Real.log p)^8 := by positivity
  rw [sharpShortfall,←one_div,div_le_div_iff₀ hp den,one_mul]
  have h := mul_le_mul_of_nonneg_right (width_monomial hp big) root.le
  rw [Real.mul_self_sqrt hp.le] at h
  convert h using 1; ring

theorem wide_double_shortfall {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2/(p:ℝ) ≤ sharpShortfall p := (div_le_div_of_nonneg_right
      (by linarith only [big]) (Nat.cast_nonneg _)).trans (wide_shortfall_scale big)

theorem wide_shortfall_pos {p : ℕ} (big : 336 ≤ Real.log (p:ℝ)) : 0 < sharpShortfall p := by
  have logPos : 0 < Real.log (p:ℝ) := by linarith
  have hp := (Real.log_pos_iff (Nat.cast_nonneg p)).mp logPos
  dsimp only [sharpShortfall]
  positivity

/-- The formula with a ceiling makes the first eligible block width even. -/
theorem wide_width_range {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    2*sharpHalfWidth p ≤ p^2+1 ∧ (p:ℝ)⁻¹ ≤ sharpShortfall p := by
  let ℓ := Real.log (p:ℝ)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hl : 336 ≤ ℓ := big
  have pos : 0 < ℓ := by linarith
  have scale : 128*ℓ*(10^6*ℓ)^8 ≤ Real.sqrt p := width_monomial hp big
  have rootPos := Real.sqrt_pos.mpr hp
  have length : 128*ℓ/sharpShortfall p ≤ p := by
    rw [sharpShortfall, div_eq_mul_inv, inv_inv]
    change 128*ℓ*(Real.sqrt p * (10^6*ℓ)^8) ≤ p
    calc
      _ = (128*ℓ*(10^6*ℓ)^8)*Real.sqrt p := by ring
      _ ≤ Real.sqrt p*Real.sqrt p := mul_le_mul_of_nonneg_right scale rootPos.le
      _ = p := Real.mul_self_sqrt hp.le
  have p3 : 3 ≤ p := by
    exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos hp])
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have even : 2*((p^2+1)/2) = p^2+1 := by obtain ⟨a,ha⟩ := odd.pow (n:=2); omega
  have evR : 2*(((p^2+1)/2:ℕ):ℝ) = (p:ℝ)^2+1 := by exact_mod_cast even
  have slpos := wide_shortfall_pos big
  constructor
  · rw [←even]
    apply Nat.mul_le_mul_left
    apply Nat.ceil_le.mpr
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 128*ℓ/sharpShortfall p) length 2
    change (128*ℓ/sharpShortfall p)^2/2 ≤ _
    linarith only [sq,evR]
  · apply inv_anti₀ (mul_pos rootPos (by positivity))
    have factor := le_mul_of_one_le_left (pow_nonneg (show 0 ≤ 10^6*ℓ by positivity) 8)
      (show 1 ≤ 128*ℓ by linarith only [hl])
    change Real.sqrt p * (10^6*ℓ)^8 ≤ p
    exact (mul_le_mul_of_nonneg_left (factor.trans scale) rootPos.le).trans_eq (Real.mul_self_sqrt hp.le)

/-- The square-root and polynomial bounds used in the error estimates hold
uniformly over all the selected block widths. -/
theorem wide_width_scale {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (hb : 2*sharpHalfWidth p ≤ b) :
    (p:ℝ)*(Real.log p)^18 ≤ b ∧ p ≤ b ∧ 400 ≤ b := by
  let ℓ := Real.log (p:ℝ)
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; linarith
  have w := sharp_width_lower hb
  have ident : 128*ℓ/sharpShortfall p = (Real.sqrt p*ℓ^9) * (128*(10^6:ℝ)^8) := by
    rw [sharpShortfall,div_eq_mul_inv,inv_inv]; dsimp [ℓ]; ring
  rw [ident] at w
  have root : Real.sqrt p*ℓ^9 ≤ Real.sqrt b :=
    (le_mul_of_one_le_right (by positivity) (by norm_num)).trans w
  have bound := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt p*ℓ^9) root 2
  rw [mul_pow,Real.sq_sqrt hp.le,←pow_mul,Real.sq_sqrt (Nat.cast_nonneg b)] at bound
  have pb : p ≤ b := by
    exact_mod_cast (le_mul_of_one_le_right hp.le (one_le_pow₀ hℓ (n:=18))).trans bound
  refine ⟨bound,pb,le_trans ?_ pb⟩
  have sq := Real.pow_div_factorial_le_exp (Real.log (p:ℝ)) (by linarith only [big]) 2
  rw [Real.exp_log hp] at sq
  exact_mod_cast (show 400 ≤ (p:ℝ) by
    norm_num [Nat.factorial] at sq
    nlinarith only [sq, pow_le_pow_left₀ (by norm_num : 0≤(336:ℝ)) big 2])

theorem wide_shortfall_le_one {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    sharpShortfall p ≤ 1 := by
  have ell : 1 ≤ (10^6:ℝ)*Real.log p := by linarith only [big]
  have root : 1 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by
    norm_num; exact_mod_cast (Fact.out : p.Prime).one_le)
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le root (one_le_pow₀ ell)

theorem wide_half_width_le_letter {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    sharpHalfWidth p ≤ (p^2+1)/2 := by
  have h := (wide_width_range big).1
  omega

theorem wide_threshold_le_letter {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    sharpThresholdSize p ≤ letterThresholdSize p := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by
    exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  exact Nat.pow_le_pow_left (catalogue_period_mono three (wide_half_width_le_letter big)) 2

/-- Explicit ceiling bound witnessing the order p (ln p)^18. -/
theorem wide_width_order {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    (2*sharpHalfWidth p:ℕ) ≤ (128^2*(10^6:ℝ)^16+2)*(p:ℝ)*(Real.log p)^18 := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have ell : 1 ≤ Real.log (p:ℝ) := by linarith only [big]
  have round := Nat.ceil_lt_add_one (div_nonneg (sq_nonneg (128*Real.log p/sharpShortfall p))
    (by norm_num : (0:ℝ)≤2))
  change (sharpHalfWidth p:ℝ) < _ at round
  have squared : (128*Real.log p/sharpShortfall p)^2 =
      128^2*(10^6:ℝ)^16*(p:ℝ)*(Real.log p)^18 := by
    rw [sharpShortfall,div_eq_mul_inv,inv_inv]
    simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
    ring
  rw [squared] at round
  push_cast
  nlinarith only [round,one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ ell (n:=18))]

end Nonadditivity.DeterministicCatalogue
