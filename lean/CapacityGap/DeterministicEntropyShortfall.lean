import CapacityGap.DeterministicEntropyIrregular
import CapacityGap.DeterministicEntropyPacked
import CapacityGap.DeterministicEntropy
import CapacityGap.DeterministicRecordBounds
import CapacityGap.FlagEntropy

/-! The uniform finite entropy shortfall on *heterogeneous* good blocks,
using the actual physical input, completion, row tests and classical flags. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative Finset RegularMasks Entropy
open scoped Classical Matrix MatrixOrder ComplexOrder

private theorem finite_penalties {p m B : ℕ} [Fact p.Prime] (Q : QualitativeParameters.Bounds p)
    (big : 10^8 ≤ Q.L) (size : p^128 ≤ m) (listBudget : Real.log (B:ℝ) ≤ 500*p) :
    perBlock p m B / m / Real.log 2 ≤ 0.001 ∧
    (((1000000+10000*Q.L^2)/m + 1000/Real.sqrt m)*(0.32*Q.L))/Real.log 2 ≤ 0.001 := by
  let P : ℝ := p
  let M : ℝ := m
  have pp : 0 < P := by dsimp [P]; exact_mod_cast (Fact.out : p.Prime).pos
  have Lp : Q.L ≤ P := by rw [Q.L_eq]; linarith only [Real.log_le_sub_one_of_pos pp]
  have lp : 0 < Q.L := by linarith only [big]
  have huge : 10000000 < P := by linarith only [big, Lp]
  have unit : 1 ≤ P := by linarith
  have sz : P^128 ≤ M := by dsimp [P,M]; exact_mod_cast size
  have root : P^3 ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul]
    exact (pow_le_pow_right₀ unit (by decide : 3*2 ≤ 128)).trans sz
  have pRoot : P ≤ Real.sqrt M := (pow_one P).symm.le.trans
    ((pow_le_pow_right₀ unit (by decide : 1≤3)).trans root)
  have rp : 0<Real.sqrt M := pp.trans_le pRoot
  have mp := Real.sqrt_pos.mp rp
  have rM : Real.sqrt M ≤ M := by
    nlinarith only [Real.sq_sqrt mp.le, mul_nonneg rp.le (show 0 ≤ Real.sqrt M - 1 by linarith only [pRoot,unit])]
  have rr : 10000000 < Real.sqrt M := huge.trans_le pRoot
  have ln2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have M1 : 1 ≤ M := (unit.trans pRoot).trans rM
  constructor
  · change (0.32*(Real.log (1+M*Real.log P)+Real.log (B:ℝ)+Real.log P))/M/Real.log 2 ≤ _
    rw [←Q.L_eq, div_le_iff₀ ln2, div_le_iff₀ mp]
    have ins : 1+M*Q.L ≤ 2*M^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left ((Lp.trans pRoot).trans rM) mp.le,
        one_le_pow₀ M1 (n:=2)]
    have lg := Real.log_le_log (by positivity : 0<1+M*Q.L) ins
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at lg
    norm_num only [Nat.cast_ofNat] at lg
    have lr := Real.log_le_sub_one_of_pos rp
    rw [Real.log_sqrt mp.le] at lr
    have bb : Real.log (B:ℝ) ≤ 500*P := listBudget
    have ln : 0.00069*M ≤ 0.001*Real.log 2*M := by
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_gt_d9]) mp.le
    nlinarith only [lg, lr, bb, Lp, pRoot, mul_lt_mul_of_pos_right rr rp,
      Real.sq_sqrt mp.le, Real.log_two_lt_d9, ln, rr]
  · change (((1000000+10000*Q.L^2)/M+1000/Real.sqrt M)*(0.32*Q.L))/Real.log 2 ≤ _
    have hpq : Q.L^2 ≤ P^2 := pow_le_pow_left₀ lp.le Lp 2
    have prod : 1000000+10000*Q.L^2 ≤ 1010000*P^2 := by
      linarith only [hpq, one_le_pow₀ unit (n:=2)]
    have Ms : P^5 ≤ M := (pow_le_pow_right₀ unit (by decide : 5≤128)).trans sz
    have s1 : (1000000+10000*Q.L^2)/M ≤ 1010000/P^3 := by
      calc
        _ ≤ (1010000*P^2)/(P^5) := div_le_div₀ (by positivity) prod (by positivity) Ms
        _ = _ := by field_simp
    have s2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1000) (by positivity : 0<P^3) root
    rw [div_le_iff₀ ln2]
    calc
      _ ≤ (1010000/P^3+1000/P^3)*(0.32*P) := mul_le_mul (add_le_add s1 s2)
        (by linarith only [Lp]) (by positivity) (by positivity)
      _ = 323520/P^2 := by field_simp; ring
      _ ≤ 0.001*Real.log 2 := by
        rw [div_le_iff₀ (by positivity : 0<P^2)]
        nlinarith only [huge, mul_lt_mul_of_pos_right huge pp, mul_nonneg (sq_nonneg P)
          (show 0≤Real.log 2 - 0.69 by linarith [Real.log_two_gt_d9])]

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)

/-- One fixed list of good local forms. Any full-rank joint input on its
physical mask system, with the doubled-Weyl moment estimate, has an entropy
shortfall of at least p⁻¹² bits per site. This quantifies the margin
uniformly for different block choices and any positive number of blocks. -/
theorem revised_mask_deficit (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L)
    (hm : 0<m) (hn : 0<n) (large : p^128 ≤ m) (ρ : DensityMatrix d) (full : ρ.matrix.PosDef)
    (η : ℝ) (hη : η ≤ ((p:ℝ)^12)⁻¹)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (lists : ∀ j, NonadditiveList.OnForm (A j).J (p^⌈300*(p:ℝ)/Real.log p⌉₊))
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2))) :
    mean (deficit (system A h₂ Y hd) ρ) Q.l ≤ ((n*m:ℕ):ℝ)*
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 - Real.log 2*((p:ℝ)^12)⁻¹) := by
  by_contra! near
  let s := ((p:ℝ)^12)⁻¹
  let δ := Real.log 2*s
  let k := p^⌈300*(p:ℝ)/Real.log p⌉₊
  let t := 15/Q.L
  let z := ((p:ℝ)^6)⁻¹
  let r := 1/Real.sqrt m
  let logtwo := Real.log 2
  have l2 : 0<logtwo := Real.log_pos one_lt_two
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0<Q.L := by linarith only [big]
  have pos : 0<s := by dsimp [s]; positivity
  have ds : δ ≤ s := mul_le_of_le_one_left pos.le (by linarith [Real.log_two_lt_d9])
  have slack : η+δ ≤ 2*s := by linarith only [ds,hη]
  obtain ⟨R,packed,trial⟩ := packed_record A h₂ Y hd Q big hm hn large ρ full δ η slack size rad near.le
  have big' : (10^8:ℝ) ≤ Real.log p := Q.L_eq ▸ big
  have huge : (1000:ℝ)<p := by linarith only [big',Real.log_le_sub_one_of_pos pp]
  have p1 : (1:ℝ) ≤ p := by linarith
  have zp : 0<z := by dsimp [z]; positivity
  have zsmall : z < Q.l := by
    have pz : (p:ℝ) ≤ (p:ℝ)^6 := (pow_one _).symm.le.trans (pow_le_pow_right₀ p1 (by decide))
    have := inv_anti₀ pp pz
    have h : (p:ℝ)⁻¹ ≤ 0.001 := by
      rw [inv_le_comm₀ pp (by norm_num), show (0.001:ℝ)⁻¹ = 1000 by norm_num]
      exact huge.le
    dsimp only [z]
    linarith only [this,h,Q.retention_lo]
  have rsmall : r ≤ ((p:ℝ)^64)⁻¹ := by
    dsimp only [r]
    rw [one_div]
    apply inv_anti₀ (by positivity)
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul]
    change (p:ℝ)^128 ≤ m
    exact_mod_cast large
  have ⟨W,I,E⟩ := trial z zp zsmall
  have ⟨wlim,ilim,elim⟩ := DeterministicContact.trial_bounds Q big (r:=r) (by dsimp [r]; positivity)
    rsmall (old:=2*(DeterministicContact.spectralScale p ^ 24)⁻¹) le_rfl (δ:=δ) (η:=η) (by linarith only [ds,pos]) (by linarith only [slack])
  have hword : 5.29 ≤ R.wordRate Q.l t/logtwo := wlim.trans (div_le_div_of_nonneg_right W l2.le)
  have hinfo : R.infoRate Q.l t/logtwo ≤ Real.logb 2 2.03+0.008 :=
    (div_le_div_of_nonneg_right I l2.le).trans ilim
  have herr : R.errorRate Q.l t ≤ 11*t := E.trans elim
  have countPos : 0 < k := pow_pos (Fact.out : p.Prime).pos _
  have countBudget : Real.log (k:ℝ) ≤ 500*p := by
    have listBits := DeterministicEntropy.list_entropy big'
    rw [Real.logb,div_le_iff₀ l2] at listBits
    dsimp only [k]
    rw [Nat.cast_pow]
    exact listBits.trans (mul_le_of_le_one_right (by positivity)
      (by linarith only [Real.log_two_lt_d9]))
  have ⟨hc,hi⟩ := finite_penalties (B:=k) Q big large countBudget
  let f := joint Q.l t (fun b c => ((regularBlocks A t b c)ᶜ.card:ℝ))/(n:ℝ)
  have hfrac := irregular_fraction A hm hn Q big size
  have hirreg : f*(0.32*Q.L)/logtwo ≤ 0.001 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac (by positivity)) l2.le).trans hi
  have row := record_lower A hm hn Q big countPos lists R packed
  rw [←Q.L_eq] at row
  change 0.32*R.wordRate Q.l t - (perBlock p m k/m + f*(0.32*Q.L)) -
    8*t*Q.L*R.errorRate Q.l t ≤ R.infoRate Q.l t at row
  have rowBits : 0.32*(R.wordRate Q.l t/logtwo) - f*(0.32*Q.L)/logtwo - perBlock p m k/m/logtwo -
      8*t*Real.logb 2 p*R.errorRate Q.l t ≤ R.infoRate Q.l t/logtwo := by
    apply le_trans _ (div_le_div_of_nonneg_right row l2.le)
    rw [Real.logb,←Q.L_eq]
    dsimp only [logtwo]
    apply le_of_eq
    ring
  exact row_budget_incompatible (p:=(p:ℝ)) big' hword (completion:=0.008) (slack:=0)
    (by simpa using hinfo) (by norm_num) hirreg hc (by simpa only [←Q.L_eq] using herr) (by
      simpa only [←Q.L_eq] using rowBits)

include h₂ hd in
/-- The same finite estimate on the actual flagged mask channel, allowing
arbitrary mixed and singular signal states in the Holevo optimization. -/
theorem revised_mask_holevo (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L)
    (hm : 0<m) (hn : 0<n) (large : p^128 ≤ m) (η : ℝ) (hη : η ≤ ((p:ℝ)^12)⁻¹)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (lists : ∀ j, NonadditiveList.OnForm (A j).J (p^⌈300*(p:ℝ)/Real.log p⌉₊))
    (rad : ∀ ρ : DensityMatrix d, ρ.matrix.PosDef →
      (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2))) :
    (Flagged.maskChannel Q.l (by linarith only [Q.retention_lo]) (by linarith only [Q.retention_hi])
      (noise A Y)).holevo ≤ ((n*m:ℕ):ℝ)*
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 - Real.log 2*((p:ℝ)^12)⁻¹) := by
  apply FlagEntropy.mask_holevo
  apply Collision.entropy_bound_of_full_rank
  intro ρ full
  exact revised_mask_deficit A h₂ Y hd Q big hm hn large ρ full η hη size lists (rad ρ full)

set_option exponentiation.threshold 4096 in
/-- The earlier margin at the original catalogue width follows by weakening
the finite shortfall. This is the statement used by the original challenge. -/
theorem mask_deficit (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L)
    (hm : 0<m) (hn : 0<n) (large : p^4096 ≤ m) (ρ : DensityMatrix d) (full : ρ.matrix.PosDef)
    (η : ℝ) (hη : η ≤ ((p:ℝ)^128)⁻¹)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (lists : ∀ j, NonadditiveList.OnForm (A j).J (p^⌈300*(p:ℝ)/Real.log p⌉₊))
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2))) :
    mean (deficit (system A h₂ Y hd) ρ) Q.l ≤ ((n*m:ℕ):ℝ)*
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 - Real.log 2*((p:ℝ)^128)⁻¹) := by
  have one : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have positive : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have weak : ((p:ℝ)^128)⁻¹ ≤ ((p:ℝ)^12)⁻¹ :=
    inv_anti₀ (pow_pos positive _) (pow_le_pow_right₀ one (by decide))
  have relax : p^128 ≤ p^4096 := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by decide)
  have width : p^128 ≤ m := relax.trans large
  apply (revised_mask_deficit A h₂ Y hd Q big hm hn width ρ full η (hη.trans weak) size lists rad).trans
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left weak (Real.log_nonneg (by norm_num))) _)
    (Nat.cast_nonneg _)

include h₂ hd in
theorem mask_holevo (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L)
    (hm : 0<m) (hn : 0<n) (large : p^4096 ≤ m) (η : ℝ) (hη : η ≤ ((p:ℝ)^128)⁻¹)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (lists : ∀ j, NonadditiveList.OnForm (A j).J (p^⌈300*(p:ℝ)/Real.log p⌉₊))
    (rad : ∀ ρ : DensityMatrix d, ρ.matrix.PosDef →
      (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2))) :
    (Flagged.maskChannel Q.l (by linarith only [Q.retention_lo]) (by linarith only [Q.retention_hi])
      (noise A Y)).holevo ≤ ((n*m:ℕ):ℝ)*
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 - Real.log 2*((p:ℝ)^128)⁻¹) := by
  apply FlagEntropy.mask_holevo
  apply Collision.entropy_bound_of_full_rank
  intro ρ full
  exact mask_deficit A h₂ Y hd Q big hm hn large ρ full η hη size lists (rad ρ full)

end Nonadditivity.DeterministicEntropy.Physical
