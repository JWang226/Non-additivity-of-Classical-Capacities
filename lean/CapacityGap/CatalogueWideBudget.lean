import CapacityGap.CatalogueWideWidths
import CapacityGap.CurrentWeightedNet

/-! Numerical margins in the finite heterogeneous trial at the S16 width.
The logarithms of probabilities in exponents are natural. The rate, word
entropy, memory information, and row penalties in the conclusions are in bits. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

variable {p m : ℕ} [Fact p.Prime]

/-- The list size and discarded irregular blocks each cost at most one
thousandth of a bit per coordinate. -/
theorem wide_row_losses (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (width : 2*sharpHalfWidth p ≤ m) :
    (Real.logb 2 (1+(m:ℝ)*Real.logb 2 p)+Real.logb 2 (NonadditiveList.weightedWordCutoff p)+Real.logb 2 p)/m ≤ 0.001 ∧
    (200/Real.sqrt m+10^6/((15/Q.L)*m))*Real.logb 2 p ≤ 0.001 := by
  let L := Q.L
  let M : ℝ := m
  let root := Real.sqrt M
  have lp : 0 < L := by dsimp [L]; linarith only [big]
  have L1 : 1 ≤ L := by dsimp [L]; linarith only [big]
  have bigp := Q.L_eq ▸ big
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have pp1 : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have sz : (p:ℝ)*L^18 ≤ M := by simpa only [L,Q.L_eq,M] using (wide_width_scale bigp width).1
  have Lp : L ≤ (p:ℝ) := by dsimp only [L]; rw [Q.L_eq]; linarith only [Real.log_le_sub_one_of_pos pp]
  have sq : root^2=M := Real.sq_sqrt (Nat.cast_nonneg m)
  have root4 : L^4 ≤ root := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul]
    exact ((pow_le_pow_right₀ L1 (by decide : 4*2 ≤ 18)).trans
      (le_mul_of_one_le_left (pow_nonneg lp.le _) pp1)).trans sz
  have rL : L ≤ root := ((pow_one L).symm.le.trans (pow_le_pow_right₀ L1 (by decide : 1≤4))).trans root4
  have rp : 0 < root := lp.trans_le rL
  have mp : 0 < M := (pow_pos rp 2).trans_eq sq
  have rr : root ≤ M := by nlinarith only [sq,mul_nonneg rp.le (show 0≤root-1 by linarith)]
  have list := NonadditiveList.weighted_log_cutoff p bigp
  have count : Real.log (NonadditiveList.weightedWordCutoff p:ℝ) ≤ 300*p := by
    rw [Real.logb,div_le_iff₀ (Real.log_pos one_lt_two)] at list
    exact list.trans (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9]))
  have l2 := Real.log_pos one_lt_two
  have l2lo : 0.69 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have bigL : 336 ≤ L := big
  have power : 10^8 ≤ L^4 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤336) bigL 4]
  have large : 10^8 ≤ root := power.trans root4
  have pScaled : 10^8*(p:ℝ) ≤ M := by
    apply le_trans _ sz
    nlinarith only [mul_le_mul_of_nonneg_left (power.trans (pow_le_pow_right₀ L1 (by decide : 4 ≤ 18))) pp.le]
  have logAlphabet : Real.logb 2 (p:ℝ) ≤ 2*L := by
    rw [Real.logb,←Q.L_eq,div_le_iff₀ l2]
    nlinarith only [mul_nonneg lp.le (show 0≤2*Real.log 2-1 by linarith only [l2lo])]
  constructor
  · have ins : 1+M*Real.logb 2 p ≤ 3*M^2 := by
      have a := mul_le_mul_of_nonneg_left logAlphabet mp.le
      have b := mul_le_mul_of_nonneg_left (rL.trans rr) mp.le
      nlinarith only [a,b,one_le_pow₀ (L1.trans (rL.trans rr)) (n:=2)]
    have lg := Real.log_le_log (show 0<1+M*Real.logb 2 p by
      rw [Real.logb,←Q.L_eq]; positivity) ins
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lg
    have ln := Real.log_le_sub_one_of_pos rp
    change Real.log (Real.sqrt M) ≤ root-1 at ln
    rw [Real.log_sqrt mp.le] at ln
    have comparison : Real.log (1+M*Real.logb 2 p) ≤ 4*root := by
      norm_num only [Nat.cast_ofNat] at lg
      linarith only [lg,ln,Real.log_le_sub_one_of_pos (by norm_num : 0<(3:ℝ))]
    have space : 10^8*root ≤ M := by nlinarith only [mul_le_mul_of_nonneg_right large rp.le,sq]
    have allowed : 0.00069*M ≤ 0.001*Real.log 2*M :=
      mul_le_mul_of_nonneg_right (by linarith only [l2lo]) mp.le
    rw [div_le_iff₀ mp]
    apply (mul_le_mul_iff_of_pos_right l2).mp
    simp only [Real.logb,add_mul,div_mul_cancel₀ _ l2.ne']
    change Real.log (1+M*Real.logb 2 p)+Real.log (NonadditiveList.weightedWordCutoff p:ℝ)+Real.log p ≤ _
    rw [←Q.L_eq]
    linarith only [comparison,count,Lp,pScaled,space,allowed]
  · let u := 200/root+10^6/((15/L)*M)
    have u0 : 0≤u := by dsimp [u]; positivity
    have scale : 1000000*L ≤ root := by
      apply le_trans _ root4
      have factor := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤336) bigL 3
      have factor' : 1000000 ≤ L^3 := by linarith only [factor]
      nlinarith only [mul_le_mul_of_nonneg_right factor' lp.le]
    have uBound : u ≤ 201/root := by
      have num : (10^6:ℝ)*L/15 ≤ root := by linarith only [scale,lp]
      have cost : ((10^6:ℝ)*L/15)/M ≤ 1/root := by
        rw [div_le_div_iff₀ mp rp,one_mul]
        nlinarith only [mul_le_mul_of_nonneg_right num rp.le,sq]
      dsimp only [u]
      rw [show (10^6:ℝ)/((15/L)*M) = (10^6*L/15)/M by field_simp]
      linarith only [cost,show (200:ℝ)/root+1/root=201/root by ring]
    change u*Real.logb 2 p ≤ 0.001
    refine (mul_le_mul_of_nonneg_left logAlphabet u0).trans
      ((mul_le_mul_of_nonneg_right uBound (by positivity : 0≤2*L)).trans ?_)
    rw [div_mul_eq_mul_div,div_le_iff₀ rp]
    linarith only [scale,lp]

end Nonadditivity.DeterministicCatalogue
