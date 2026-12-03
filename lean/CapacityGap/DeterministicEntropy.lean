import CapacityGap.SMBinWidth
import CapacityGap.SMReportedBits
import CapacityGap.SMBlockInformation

/-! Finite estimates for the deterministic construction. All entropies in the
statements are in bits. The spectral estimates are for arbitrary actual pairs
of density matrices, including pairs with zero mean defect. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- The explicit choice of bin width on a list of local blocks is independent
of the number of blocks, the states, and the underlying form. -/
theorem spectral_width {p : ℕ} (hp : 5 ≤ p) :
    SMBinWidth.width (p^15) (((p:ℝ)^62)⁻¹) = ((p:ℝ)^15)⁻¹ := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  have pp : (0:ℝ) < p := by linarith
  have pos : 0 < ((p:ℝ)^15)⁻¹ := by positivity
  have sq : 25 ≤ (p:ℝ)^2 := by nlinarith only [sq_nonneg ((p:ℝ)-5), hp']
  have bound : 25 * ((p:ℝ)^62)⁻¹ ≤ (((p:ℝ)^15)⁻¹ ^ 2)^2 := by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (by positivity)]
    field_simp
    calc
      (p:ℝ)^ (15*2*2) * 25 ≤ p ^ (15*2*2) * p ^ 2 := by gcongr
      _ = _ := by ring
  rw [SMBinWidth.width, Nat.cast_pow, max_eq_left]
  exact Real.sqrt_le_iff.mpr ⟨pos.le, Real.sqrt_le_iff.mpr ⟨sq_nonneg _, bound⟩⟩

open Entropy Affinity in
open scoped MatrixOrder ComplexOrder in
/-- Applying the finite spectral estimate to a normalized ensemble of restored
and masked states. The input bound is the averaged collision/relative-entropy
remainder, before binning; the output is the actual Born bin-match probability. -/
theorem spectral_bin_match {p : ℕ} (hp : 5 ≤ p)
    {I d : Type*} [Fintype I] [Fintype d] [DecidableEq d]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (a b : I → DensityMatrix d) {K : ℝ} (hK : 0 < K)
    (dom : ∀ i, ∃ M : ℝ, (a i).matrix ≤ M • (b i).matrix)
    (remainder : ∑ i, w i * (Real.exp (-Real.log K / 2) * Real.sqrt (collision (a i) (b i)) -
        1 - (relativeEntropy (a i) (b i) - Real.log K) / 2) ≤ ((p:ℝ)^62)⁻¹) :
    let ω := ((p:ℝ)^15)⁻¹
    1-ω ≤ ∑ i, w i * ∑ r, SMBinWidth.pairMass (a i) (b i) r *
      max (1 - |SMBinWidth.mismatch (a i) (b i) K r| / ω) 0 := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hsmall : SMBinWidth.width (p^15) (((p:ℝ)^62)⁻¹) ≤ 1 := by
    rw [spectral_width hp]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1)
  have hp0 : 0 < p := by omega
  simpa only [spectral_width hp] using
    SMBinWidth.spectral_mean_match w hw hn a b hK dom (m := p^15) (pow_pos hp0 _) hsmall remainder

/-- The square-root measurement costs at most three times the chosen bin
width once the average spectral match is at least one minus that width. -/
theorem bin_rejection {ω : ℝ} (hω : 0 ≤ ω) (hsmall : ω ≤ 1) :
    1 - (2:ℝ)^(-ω) * (1-ω)^2 ≤ 3*ω := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have hexp := Real.add_one_le_exp (Real.log 2 * -ω)
  have base : 1-ω ≤ Real.exp (Real.log 2 * -ω) := by
    nlinarith only [hexp, mul_nonneg hω (show 0 ≤ 1-Real.log 2 by linarith [Real.log_two_lt_d9])]
  have h := mul_le_mul_of_nonneg_right base (sq_nonneg (1-ω))
  nlinarith only [h, mul_nonneg (sq_nonneg ω) (show 0 ≤ 3-ω by linarith)]

/-- Row-translation loss from the affinity bound, including its displacement
factor. The result uses the exact choice t = 15 / ln p. -/
theorem translated_rejection {p k : ℝ} (big : 10^8 ≤ Real.log p) (pp : 0 < p) (hk : 1 ≤ k) :
    let t := 15/Real.log p
    1 - (2:ℝ)^(-13*t) + 2*(p/k)*Real.sqrt (14*(p^15)⁻¹) < 11*t := by
  intro t
  have hbig : (14:ℝ) ≤ p := by linarith only [big, Real.log_le_sub_one_of_pos pp]
  have hp : 1 ≤ p := by linarith
  have hl : 0 < Real.log p := by linarith only [big]
  have ht : 0 < t := div_pos (by norm_num) hl
  have sq : 14*(p^15)⁻¹ ≤ (p^2)⁻¹ ^ 2 := by
    rw [inv_pow, ← pow_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    field_simp
    calc
      14*p^(2*2) ≤ p*p^(2*2) := by gcongr
      _ = p^5 := by ring
      _ ≤ p^15 := pow_le_pow_right₀ hp (by decide)
  have root : Real.sqrt (14*(p^15)⁻¹) ≤ (p^2)⁻¹ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, sq⟩
  have scale : p/k ≤ p := (div_le_self pp.le hk)
  have loss : 2*(p/k)*Real.sqrt (14*(p^15)⁻¹) ≤ t := by
    calc
      _ ≤ 2*p*(p^2)⁻¹ := by gcongr
      _ = 2/p := by field_simp
      _ ≤ t := by
        change 2/p ≤ 15/Real.log p
        rw [div_le_div_iff₀ pp hl]
        linarith only [Real.log_le_sub_one_of_pos pp, pp]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have exp := Real.add_one_le_exp (Real.log 2 * (-13*t))
  nlinarith only [loss, exp, mul_pos ht
    (show 0 < 10-13*Real.log 2 by linarith [Real.log_two_lt_d9])]

/-- The numerical contradiction in bits, evaluated at finite size. Inputs are
the word entropy, the retained-register entropy budget and the finite row-query
inequality on that same register. The two loss terms are the irregular-block
and counting costs per coordinate. -/
theorem row_budget_incompatible {p I H err irregular count completion slack : ℝ}
    (big : 10^8 ≤ Real.log p)
    (word : 5.29 ≤ H)
    (memory : I ≤ Real.logb 2 2.03 + completion + 2*slack)
    (smallBudget : completion + 2*slack ≤ 0.008)
    (hIrregular : irregular ≤ 0.001) (hCount : count ≤ 0.001)
    (rejection : err ≤ 11*(15/Real.log p))
    (row : 0.32*H - irregular - count - 8*(15/Real.log p)*Real.logb 2 p*err ≤ I) :
    False := by
  have hl : 0 < Real.log p := by linarith only [big]
  have ht : 0 < 15/Real.log p := div_pos (by norm_num) hl
  have logbits : 0 < Real.logb 2 p := div_pos hl log_two_pos
  have memoryConst : Real.logb 2 2.03 < 1.022 := by
    rw [Real.logb, div_lt_iff₀ log_two_pos, show (2.03:ℝ)=2*1.015 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.015), Real.log_two_gt_d9]
  have err' := mul_le_mul_of_nonneg_left rejection (show 0 ≤ 8*(15/Real.log p)*Real.logb 2 p by positivity)
  have id : 8*(15/Real.log p)*Real.logb 2 p*(11*(15/Real.log p)) =
      19800 / (Real.log p * Real.log 2) := by
    rw [Real.logb]
    field_simp [ne_of_gt log_two_pos, ne_of_gt hl]
    ring
  rw [id] at err'
  have small : 19800/(Real.log p * Real.log 2) < 0.001 := by
    rw [div_lt_iff₀ (mul_pos hl log_two_pos)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr big) log_two_pos.le, Real.log_two_gt_d9]
  have lower : 1.68 < I := by linarith only [row, word, hIrregular, hCount, err', small]
  linarith only [lower, memory, smallBudget, memoryConst]

/-- Finite completion cost, slope loss, and word entropy. The only input about
the word here is its entropy inequality before the estimates of the constants. -/
theorem finite_word_budget {p b w W H s v : ℝ} (pp : 0 < p)
    (big : 10^8 ≤ Real.log p) (size : p^4096 ≤ b)
    (hw : w ≤ 1) (hW : 3.675 / Real.log 2 ≤ (w*(15/Real.log p))*W)
    (hs : s ≤ (p^128)⁻¹) (hv : v ≤ 5*(p^64)⁻¹)
    (word : (w*(15/Real.log p))*(W-v) - (Real.sqrt b)⁻¹ * Real.logb 2 p ≤ H)
    (hw0 : 0 ≤ w) :
    5.29 ≤ H ∧ (Real.sqrt b)⁻¹ * Real.logb 2 p + 2*s ≤ 0.008 := by
  have huge : (10000:ℝ) ≤ p := by linarith only [big, Real.log_le_sub_one_of_pos pp]
  have hp1 : 1 ≤ p := by linarith
  have hl : 0 < Real.log p := by linarith only [big]
  have t0 : 0 ≤ 15 / Real.log p := by positivity
  have t1 : 15 / Real.log p ≤ 1 := (div_le_one hl).mpr (by linarith only [big])
  have wp : 0 ≤ w*(15/Real.log p) := mul_nonneg hw0 t0
  have w1 : w*(15/Real.log p) ≤ 1 := mul_le_one₀ hw t0 t1
  have small (a : ℕ) (ha : 1 ≤ a) : (p^a)⁻¹ ≤ 0.0001 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc
      (0.0001:ℝ)⁻¹ = 10000 := by norm_num
      _ ≤ p := huge
      _ = p^1 := (pow_one _).symm
      _ ≤ p^a := pow_le_pow_right₀ hp1 ha
  have L : Real.logb 2 p ≤ 2*p := by
    rw [Real.logb, div_le_iff₀ log_two_pos]
    nlinarith only [Real.log_le_sub_one_of_pos pp, mul_nonneg pp.le
      (show 0 ≤ 2*Real.log 2-1 by linarith [Real.log_two_gt_d9])]
  have root : p^2 ≤ Real.sqrt b := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hp1 (by decide : 2*2 ≤ 4096)).trans size
  have cost : (Real.sqrt b)⁻¹ * Real.logb 2 p ≤ 0.0002 := by
    calc
      _ ≤ (p^2)⁻¹ * (2*p) := by
        apply mul_le_mul (inv_anti₀ (by positivity) root) L (div_nonneg hl.le log_two_pos.le)
        positivity
      _ = 2*p⁻¹ := by field_simp
      _ ≤ 0.0002 := by have := small 1 (by decide); rw [pow_one] at this; linarith
  have loss := mul_le_mul_of_nonneg_left hv wp
  have localCost : w*(15/Real.log p)*v ≤ 0.0005 := by
    have upper := mul_le_of_le_one_left (by positivity : 0 ≤ 5*(p^64)⁻¹) w1
    linarith only [loss, upper, small 64 (by decide)]
  have base : 5.30 < 3.675 / Real.log 2 := by
    rw [lt_div_iff₀ log_two_pos]
    linarith only [Real.log_two_lt_d9]
  constructor
  · linarith only [word, hW, cost, localCost, base]
  · linarith only [cost, hs, small 128 (by decide)]

open Entropy Finset in
open scoped Classical MatrixOrder ComplexOrder in
/-- Actual finite cq records with independent row maps for each block.
The lower information inequality is derived from prefix conditioning and
list recovery for those maps, so it permits different residual forms and
entanglement across all the blocks. The entropies are in bits per site,
and the errors are the mean Born rejection probabilities per site. -/
theorem heterogeneous_record_lower {p m n B : ℕ} [Fact p.Prime]
    {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]
    (hm : 0 < m) (hn : 0 < n) (big : (10^8:ℝ) ≤ Real.log p)
    (hB : 0 < B) (k : ℝ) (hk : 1 ≤ k) (hsmall : Real.log k ≤ Real.log p / 2)
    (b q : Fin n → ℕ) (reg : Finset (Fin n)) (hq : ∀ j ∈ reg, 0 < q j)
    (hb : ∀ j, b j ≤ m) (ratio : ∀ j ∈ reg, (b j:ℝ) ≤ 8*(15/Real.log p)*q j)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (ρ : X → DensityMatrix d)
    (f : ∀ j, X → Fin (b j) → ZMod p) (inj : ∀ x y, (∀ j, f j x = f j y) → x=y)
    (g : ∀ j, Fin (q j) → (Fin (b j) → ZMod p) → ZMod p)
    (E : ∀ j, Fin (q j) → ZMod p → Matrix d d ℂ)
    (h₀ : ∀ j i y, 0 ≤ E j i y) (h₁ : ∀ j i y, E j i y ≤ 1)
    (pack : ∀ j ∈ reg, ∀ i, ∑ y, E j i y ≤ k • (1 : Matrix d d ℂ))
    (recover : ∀ j ∈ reg, NonadditiveList.Recovers (g j) p B) :
    let sites := (n:ℝ)*m
    let bits := sites * Real.log 2
    let word := shannon w
    let info := (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x*(ρ x).vonNeumann
    let errors := ∑ j, ∑ i, ∑ x, w x*(1-((ρ x).matrix * E j i (g j i (f j x))).trace.re)
    let count := (n:ℝ)*(0.32*(Real.log (1+(m:ℝ)*Real.log p) + Real.log (B:ℝ) + Real.log p))
    let irregular := (regᶜ.card:ℝ)*(0.32*m*Real.log p)
    0.32*(word/bits) - irregular/bits - count/bits -
        8*(15/Real.log p)*Real.logb 2 p*(errors/sites) ≤ info/bits := by
  intro sites bits word info errors count irregular
  have hl : 0 < Real.log (p:ℝ) := by linarith only [big]
  have sitepos : 0 < sites := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
  have bitpos : 0 < bits := mul_pos sitepos log_two_pos
  have ht : 0 ≤ 15/Real.log (p:ℝ) := by positivity
  have raw := SMRows.block_information big hB k hk hsmall b q reg hq hb ratio ht w hw hs ρ
    f inj g E h₀ h₁ pack recover
  change 0.32*word - (count+irregular) - 8*(15/Real.log p)*Real.log p*errors ≤ info at raw
  calc
    _ = (0.32*word - (count+irregular) - 8*(15/Real.log p)*Real.log p*errors)/bits := by
      dsimp only [bits]
      rw [Real.logb]
      field_simp [sitepos.ne', log_two_pos.ne', hl.ne']
      ring
    _ ≤ info/bits := div_le_div_of_nonneg_right raw bitpos.le

/-- Average the heterogeneous row lower bound over the classical flags before
using the word and memory budgets. Individual flag branches can be irregular
and need not satisfy either of those budgets. -/
theorem averaged_row_budget_incompatible {ι : Type*} [Fintype ι]
    {p : ℝ} (big : 10^8 ≤ Real.log p) (mass : ι → ℝ) (nonneg : ∀ j, 0 ≤ mass j)
    (word information irregular count errors : ι → ℝ)
    (rows : ∀ j, 0.32*word j - irregular j - count j -
        8*(15/Real.log p)*Real.logb 2 p*errors j ≤ information j) :
    let avg := fun f : ι → ℝ => ∑ j, mass j*f j
    5.29 ≤ avg word → avg information ≤ Real.logb 2 2.03 + 0.008 →
    avg irregular ≤ 0.001 → avg count ≤ 0.001 → avg errors ≤ 11*(15/Real.log p) → False := by
  intro avg hword hinfo hirreg hcount herr
  apply row_budget_incompatible big hword (completion := 0.008) (slack := 0)
    (by simpa using hinfo) (by norm_num) hirreg hcount herr
  have r := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (rows j) (nonneg j)
  dsimp only [avg]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (mass _) (0.32:ℝ),
    mul_left_comm (mass _) (8*(15/Real.log p)*Real.logb 2 p), ← Finset.mul_sum] at r
  exact r

/-- The explicit list-size cut-off contributes at most 500p bits. -/
theorem list_entropy {p : ℕ} (big : (10^8 : ℝ) ≤ Real.log p) :
    Real.logb 2 ((p:ℝ)^⌈300*(p:ℝ)/Real.log p⌉₊) ≤ 500*p := by
  have hl : 0 < Real.log (p:ℝ) := by linarith only [big]
  have pos : 0 < (p:ℝ) := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg p)).mp hl)
  have ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 300*(p:ℝ)/Real.log p)
  have scale := mul_le_mul_of_nonneg_right ceil.le hl.le
  rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at scale
  rw [Real.logb, Real.log_pow, div_le_iff₀ log_two_pos]
  nlinarith only [scale, Real.log_le_sub_one_of_pos pos, mul_nonneg pos.le
    (show 0 ≤ 500*Real.log 2-301 by linarith [Real.log_two_gt_d9])]

/-- The two finite penalties in the row lower bound for the explicit local
dimension. The count includes the rounding/binning cost, the list bound,
and one extra local Weyl label. -/
theorem finite_row_overheads {p b B : ℝ} (pp : 0 < p) (big : 10^8 ≤ Real.log p)
    (size : p^4096 ≤ b) (listSize : Real.logb 2 B ≤ 500*p) :
    let t := 15/Real.log p
    let L := Real.logb 2 p
    (31/b + 20/Real.sqrt b + 1/(t*b))*L < 0.001 ∧
      (Real.logb 2 (4*(1+b*L))+Real.logb 2 B+L)/b < 0.001 := by
  intro t L
  have huge : (1000000:ℝ) < p := by linarith only [big, Real.log_le_sub_one_of_pos pp]
  have hp1 : 1 ≤ p := by linarith
  have hl : 0 < Real.log p := by linarith only [big]
  have ht : 0 < t := div_pos (by norm_num) hl
  have L0 : 0 < L := div_pos hl log_two_pos
  have Lp : L ≤ 2*p := by
    change Real.log p / Real.log 2 ≤ _
    rw [div_le_iff₀ log_two_pos]
    nlinarith only [Real.log_le_sub_one_of_pos pp, mul_nonneg pp.le
      (show 0 ≤ 2*Real.log 2-1 by linarith [Real.log_two_gt_d9])]
  have q4 : p^4 ≤ b := (pow_le_pow_right₀ hp1 (by decide : 4≤4096)).trans size
  have root : p^2 ≤ Real.sqrt b := by
    apply Real.le_sqrt_of_sq_le
    simpa only [← pow_mul] using q4
  have sqp : p ≤ p^2 := (pow_one p).symm.le.trans (pow_le_pow_right₀ hp1 (by decide))
  have pRoot := sqp.trans root
  have rb : 0 < Real.sqrt b := pp.trans_le pRoot
  have b0 := Real.sqrt_pos.mp rb
  have r1 : 1 ≤ Real.sqrt b := hp1.trans pRoot
  have rB : Real.sqrt b ≤ b := by
    nlinarith only [Real.sq_sqrt b0.le, mul_nonneg (sub_nonneg.mpr r1) rb.le]
  have tp : 1/t ≤ p := by
    dsimp only [t]
    rw [one_div_div]
    linarith only [Real.log_le_sub_one_of_pos pp, pp]
  have probability : 31/b+20/Real.sqrt b+1/(t*b) ≤ 52/Real.sqrt b := by
    have h1 : 31/b ≤ 31/Real.sqrt b := div_le_div_of_nonneg_left (by norm_num) rb rB
    have h3 : 1/(t*b) ≤ 1/Real.sqrt b := by
      calc
        _ = (1/t)/b := by ring
        _ ≤ Real.sqrt b/b := div_le_div_of_nonneg_right (tp.trans pRoot) b0.le
        _ = 1/Real.sqrt b := by field_simp; nlinarith only [Real.sq_sqrt b0.le]
    simp only [div_eq_mul_inv] at h1 h3 ⊢
    linarith only [h1,h3]
  constructor
  · calc
      _ ≤ (52/Real.sqrt b)*(2*p) := mul_le_mul probability Lp L0.le (by positivity)
      _ = 104*p/Real.sqrt b := by ring
      _ ≤ 104*p/(p^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) root
      _ = 104/p := by field_simp
      _ < 0.001 := (div_lt_iff₀ pp).mpr (by linarith only [huge])
  · have raw : 1+b*L ≤ 4*b^2 := by
      have LL : L ≤ 2*b := Lp.trans (by linarith only [pRoot,rB])
      nlinarith only [mul_le_mul_of_nonneg_left LL b0.le, one_le_pow₀ (r1.trans rB) (n:=2)]
    have logBound : Real.log (4*(1+b*L)) ≤ Real.log (16*b^2) :=
      Real.log_le_log (by positivity) (by linarith only [raw])
    rw [Real.log_mul (x := (16:ℝ)) (by norm_num) (by positivity), Real.log_pow,
      show (16:ℝ)=2^4 by norm_num, Real.log_pow] at logBound
    norm_num only [Nat.cast_ofNat] at logBound
    have bin : Real.logb 2 (4*(1+b*L)) ≤ 4 + 8*Real.sqrt b := by
      rw [Real.logb, div_le_iff₀ log_two_pos]
      have logRoot := Real.log_le_sub_one_of_pos rb
      rw [Real.log_sqrt b0.le] at logRoot
      nlinarith only [logBound, logRoot, mul_nonneg rb.le
        (show 0 ≤ 8*Real.log 2-4 by linarith [Real.log_two_gt_d9])]
    rw [div_lt_iff₀ b0]
    have R : (1000000:ℝ) < Real.sqrt b := huge.trans_le pRoot
    have large := mul_lt_mul_of_pos_right R rb
    nlinarith only [bin, listSize, Lp, pRoot, R, large, Real.sq_sqrt b0.le]

end Nonadditivity.DeterministicEntropy
