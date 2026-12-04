import CapacityGap.CatalogueSharpQueries
import CapacityGap.CatalogueSharpRecord
import CapacityGap.CatalogueWideBudget
import CapacityGap.CatalogueTrialBudget
import CapacityGap.SMWidePhysicalSecants
import CapacityGap.CatalogueWideRows
import CapacityGap.SMFiniteCompletion
import CapacityGap.SMFiniteTiltWideAccuracy
import CapacityGap.CatalogueWideIrregular

/-! The finite heterogeneous entropy shortfall at the revised catalogue width. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting RegularMasks
open Entropy Affinity Finset DeterministicCatalogue
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin (n*m) → Bool

set_option maxHeartbeats 3000000 in
/-- The entropy deficit of the physical mask channel is uniformly short of its
purity ceiling. The input may be singular and entangled across any positive
number of distinct good blocks. The moment overhead is measured in nats. -/
theorem wide_mask_deficit (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (Q : QualitativeParameters.Bounds p) (big : 336≤Q.L) (hm : 0<m) (hn : 0<n)
    (large : 2*sharpHalfWidth p ≤ m) (ρ : DensityMatrix d) (η : ℝ) (hη : 0≤η)
    (size : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m)
    (lists : ∀ j, NonadditiveList.OnWeightedForm (A j).J (NonadditiveList.weightedWordCutoff p))
    (rad : (∑ v, Q.u^(univ.filter (fun i => v i≠0)).card *
        Complex.normSq (ρ.matrix * Y.W v).trace) ≤
      Real.exp (((n*m:ℕ):ℝ)*(η+Real.log (1+Q.k*Q.u^2)/2))) :
    mean (deficit (system A h₂ Y hd) ρ) Q.l ≤ ((n*m:ℕ):ℝ)*
      (Q.l*Q.theta - Real.log (1+Q.k*Q.u^2)/2 + η - Real.log 2*sharpShortfall p) := by
  by_contra! near
  let N := n*m
  let S := system A h₂ Y hd
  let C := completion A
  let f := deficit S ρ
  let l2 := Real.log 2
  let ε := η/l2
  let t := 15/Q.L
  let r := 1/Real.sqrt m
  let θ := (1-Q.l)*t
  let x := ((10^6*Q.L)^4)⁻¹
  let s := sharpShortfall p
  let W := Q.theta/l2
  let ellB := Q.L/l2
  let h (v : ℝ) := mean f v/((N:ℝ)*l2)
  let δ := Q.l*W-Real.logb 2 (1+Q.k*Q.u^2)/2+ε-h Q.l
  have lpos : 0<l2 := Real.log_pos one_lt_two
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0<Q.L := by linarith only [big]
  have HN : 0<N := Nat.mul_pos hn hm
  have Npos : 0<(N:ℝ) := Nat.cast_pos.mpr HN
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hl : 0<Q.l := by linarith only [Q.retention_lo]
  have hl' : Q.l<1 := by linarith only [Q.retention_hi]
  have ht : 0<t := div_pos (by norm_num) lp
  obtain ⟨half,high,_,_⟩ := QualitativeParameters.wide_channel_parameters Q big
  have ht' : t ≤ 0.045 := (div_le_iff₀ lp).mpr (by linarith only [big])
  have hθ : 0<θ := mul_pos (sub_pos.mpr hl') ht
  have hθ' : Q.l+2*θ≤0.55 := by
    have θt : θ≤0.5*t := mul_le_mul_of_nonneg_right (by linarith only [half]) ht.le
    linarith only [high,ht',θt]
  have hL : Q.l∈Set.Icc 0 1 := ⟨hl.le,hl'.le⟩
  have hT : t∈Set.Icc 0 1 := ⟨ht.le,by linarith only [ht']⟩
  have Wbits : Real.logb 2 ((p:ℝ)/Q.root)=W := by rw [Real.logb,←Q.theta_eq]
  have ellBits : Real.logb 2 (p:ℝ)=ellB := by rw [Real.logb,←Q.L_eq]
  have radial : ∑ v, Q.u^(univ.filter (fun i => v i≠0)).card*Complex.normSq (ρ.matrix*S.W v).trace ≤
      (2:ℝ)^((N:ℝ)*(Real.logb 2 (1+Q.k*Q.u^2)/2+ε)) := by
    apply rad.trans_eq
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp only [ε,l2,Real.logb,N]
    field_simp
    ring
  have slack : δ ≤ s := by
    change (N:ℝ)*(Q.l*Q.theta-Real.log (1+Q.k*Q.u^2)/2+η-l2*s) < mean f Q.l at near
    change Q.l*(Q.theta/l2)-(Real.log (1+Q.k*Q.u^2)/l2)/2+η/l2-mean f Q.l/((N:ℝ)*l2) ≤ s
    apply (mul_le_mul_iff_of_pos_right (mul_pos Npos lpos)).mp
    field_simp [Npos.ne',lpos.ne']
    linarith only [near]
  have bigp : 336 ≤ Real.log (p:ℝ) := Q.L_eq ▸ big
  have localTests := SMFiniteTilt.wide_original_effects S ρ Q HN bigp radial
  dsimp only at localTests
  rw [Wbits,←Q.L_eq] at localTests
  obtain ⟨E, physical, accepted⟩ := localTests slack
  let L (b : Mask) (i : Fin N) := E (b,i)
  have denominator : 0 < (10^6:ℝ)*Q.L := by positivity
  have ω : 0 < 4/(10^6*Q.L) := div_pos (by norm_num) denominator
  have clip : (2:ℝ)^(-(4/(10^6*Q.L))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr ω.le)
  have tests (b : Mask) (i : Fin N) : 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) S.U).map (L b i)=L b i ∧
      (MaskAction.conditionalChannel b S.U).map (L b i) ≤ (Q.root/p) • 1 := by
    obtain ⟨pos,con,pack,fixed⟩ := physical (b,i)
    have unit : (2:ℝ)^(-(4/(10^6*Q.L))) • (1:Mat d) ≤ 1 := by
      simpa only [one_smul] using (smul_le_smul_of_nonneg_right clip
        (Matrix.PosSemidef.one.nonneg (n:=d) (𝕜:=ℂ)))
    exact ⟨pos,con.trans unit,fixed,by simpa only [inv_div] using pack⟩
  obtain ⟨R,packed,word,info,errEq⟩ := sharp_common_record A h₂ Y hd ρ L Q.l t Q.root hL hT Q.root_pos tests
  obtain ⟨fracBound,wordBound,divPos,divBound,infoBound,errBudget⟩ := current_trial_budget Q big large
  let count := average C Q.l t (fun _ _ _ => 1)
  have cost : mean (NonadditiveMeanCore.added C) Q.l ≤ (N:ℝ)*r := by
    rw [show C=completion A from rfl,completion_mean]
    have med : ∑ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ (n:ℝ)*Real.sqrt m := by
      simpa using sum_le_sum (s:=univ) (fun j _ => size j)
    refine med.trans_eq ?_
    dsimp only [N,r]
    rw [Nat.cast_mul]
    field_simp [(Real.sqrt_pos.mpr mp).ne']
    exact Real.sq_sqrt mp.le
  have frac : 0.47 ≤ count/(N:ℝ) := by
    have mass := NonadditiveMeanCore.mass_lower_mean C ((N:ℝ)*r) Q.l t (contains A) cost hT.2
    apply (le_div_iff₀ Npos).mpr
    calc
      _ ≤ ((1-t)*(1-Q.l-r))*(N:ℝ) := mul_le_mul_of_nonneg_right fracBound.le Npos.le
      _ = _ := by ring
      _ ≤ _ := mass
  have countP : 0<count := by
    have := (le_div_iff₀ Npos).mp frac
    linarith only [this,Npos]
  let mask (b c : Mask) := joinMask (bits (C b)) c
  let D (b c : Mask) (i : Fin N) := relativeEntropy (state S ρ (Function.update (mask b c) i true)) (state S ρ (mask b c))
  let meanD := average C Q.l t D/count/l2
  let err (b c : Mask) (i : Fin N) := residualRejection (state S ρ (mask b c)) (L b i) (Q.root/p)
  let old (b : Mask) (i : Fin N) := 1-((state S ρ (Function.update b i true)).matrix*L b i).trace.re
  let oldMean := average C Q.l t (fun b _ i => old b i)/count
  have sec := SMPhysicalSecants.wide_mask_secants S ρ Q HN big hθ hθ' radial
  dsimp only at sec
  rw [Wbits] at sec
  have gains : W-2*x ≤ deriv h Q.l ∧ h (Q.l+2*θ)-h (Q.l+θ)≤θ*W+11.68*θ^2+s+2*θ*x := sec slack
  have enlarged := SMFiniteCompletion.enlarged_mask S ρ C (contains A) HN hl hl' ht
    (by linarith only [ht']) cost countP
  have wordLower : 5.40 ≤ R.wordRate Q.l t/l2 := by
    have w := enlarged.1
    have base : 5.40 ≤ (sprinkled f (fun b => bits (C b)) Q.l t-sprinkled f (fun b => bits (C b)) Q.l 0)/((N:ℝ)*l2) := by
      apply le_trans _ w
      rw [ellBits]
      exact wordBound.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
        gains.1 hθ.le) _)
    have lower := div_le_div_of_nonneg_right word lpos.le
    change 5.40 ≤ R.wordRate Q.l t/l2
    apply base.trans
    apply le_trans _ lower
    simp only [TrialBounds.gain,TrialBounds.gain_eq,div_div]
    exact le_rfl
  have divUpper : meanD ≤ W+6*t := by
    have e := enlarged.2
    change (θ-t*r)*meanD ≤ h (Q.l+2*θ)-h (Q.l+θ)+r*Real.logb 2 p at e
    rw [ellBits] at e
    have room := (div_le_iff₀ divPos).mp divBound
    change 11.68*θ^2+s+2*θ*x+(ellB+t*W)*r ≤ 6*t*(θ-t*r) at room
    apply (mul_le_mul_iff_of_pos_left divPos).mp
    nlinarith only [gains.2,e,room]
  have infoUpper : R.infoRate Q.l t/l2 ≤ 1.03 := by
    have cap := SMFiniteCompletion.retained_entropy S ρ C (contains A) (k:=Q.root) (u:=Q.u)
      HN hL Q.root_pos (div_nonneg hη lpos.le) cost
    dsimp only at cap
    rw [←Q.k_eq,Wbits,ellBits] at cap
    change TrialBounds.memory C f (Real.log p) Q.l/l2 ≤
      Q.l*Real.logb 2 (Q.root^2/p)+Real.logb 2 (1+Q.k*Q.u^2)+r*ellB+2*δ at cap
    have sqr : Q.root^2≤(p:ℝ) := by rw [Q.root_eq]; exact_mod_cast Nat.sqrt_le' p
    have sign := Real.logb_nonpos (by norm_num : 1<(2:ℝ))
      (div_nonneg (sq_nonneg Q.root) pp.le) ((div_le_one pp).mpr sqr)
    have moment := Real.logb_le_logb_of_le (by norm_num : 1<(2:ℝ))
      (show 0<1+Q.k*Q.u^2 by nlinarith only [mul_nonneg Q.kpos.le (sq_nonneg Q.u)])
      (show 1+Q.k*Q.u^2≤2.03 by linarith only [Q.moment_weight])
    apply (div_le_div_of_nonneg_right info lpos.le).trans
    exact cap.trans (le_trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos hl.le sign,moment,slack]) infoBound)
  have oldUpper : oldMean ≤ 13/(10^6*Q.L) := by
    have pos (b : Mask) (i : Fin N) : 0 ≤ old b i := by
      let a := state S ρ (Function.update b i true)
      have bound := trace_mono a.matrix a.positive (tests b i).2.1
      simpa only [old,Matrix.mul_one,a.normalized,Complex.one_re,sub_nonneg] using bound
    have subset := sharp_omitted_subset C (contains A) hL hT HN hl' old pos
    have qa := subset.trans (mul_le_mul_of_nonneg_left accepted (sub_nonneg.mpr hL.2))
    change average C Q.l t (fun b _ i => old b i)/(N:ℝ) ≤ (1-Q.l)*(3*(4/(10^6*Q.L))) at qa
    apply (div_le_iff₀ countP).mpr
    have qr := (div_le_iff₀ Npos).mp qa
    have mass := (le_div_iff₀ Npos).mp frac
    have scaled := mul_le_mul_of_nonneg_left mass (div_nonneg (by norm_num : (0:ℝ)≤13) denominator.le)
    apply qr.trans (le_trans _ scaled)
    rw [←mul_assoc (13/(10^6*Q.L)) 0.47 (N:ℝ)]
    apply mul_le_mul_of_nonneg_right _ Npos.le
    field_simp [denominator.ne']
    linarith only [half]
  have shifted := sharp_shift_on_queries S ρ C (contains A) L err
    (fun b i => ⟨(tests b i).1,(tests b i).2.1,(tests b i).2.2.1⟩)
    Q.l t Q.root hL hT HN countP (fun b c i _ => by
      dsimp only [err,residualRejection,mask]
      rw [sub_sub_cancel]
      field_simp [Q.root_pos.ne'])
  have normalizedError := current_translated_error Q big divUpper oldUpper shifted
  have errUpper : R.errorRate Q.l t ≤ (1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p)/2 := by
    have subset := sharp_omitted_subset C (contains A) hL hT HN hl' (fun _ _ => 1) (fun _ _ => zero_le_one)
    simp only [mul_one] at subset
    change count/(N:ℝ) ≤ (1-Q.l)*(∑ j : Mask × Fin N, SMFiniteBin.omittedWeight Q.l j) at subset
    rw [(SMFiniteBin.omitted_probability HN hL.1 hl').2,mul_one] at subset
    have atMost : count/(N:ℝ) ≤ 1/2 := by linarith only [subset,half]
    have one := Real.rpow_le_one_of_one_le_of_nonpos (x:=(2:ℝ)) one_le_two (show -6*t≤0 by linarith only [ht])
    have e0 : 0≤1-(2:ℝ)^(-6*t)+27/10^6+5/Real.sqrt p := by
      linarith only [one,show 0≤(5:ℝ)/Real.sqrt p by positivity]
    change R.errorRate Q.l t = average C Q.l t err/(N:ℝ) at errEq
    rw [errEq,show average C Q.l t err/(N:ℝ) = (average C Q.l t err/count)*(count/N) by field_simp [countP.ne']]
    exact (mul_le_mul_of_nonneg_right normalizedError (div_nonneg countP.le Npos.le)).trans
      ((mul_le_mul_of_nonneg_left atMost e0).trans_eq (by ring))
  have wordCut : 0 < NonadditiveList.weightedWordCutoff p := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨countCost,irregularCost⟩ := wide_row_losses Q big large
  let fraction := joint Q.l t (fun b c => ((currentRegularBlocks A t b c)ᶜ.card:ℝ))/(n:ℝ)
  have fractionBound := wide_irregular_fraction A hm hn Q big size
  have irregular : fraction*(0.424*Q.L)/l2 ≤ 0.000424 := by
    have loss := (mul_le_mul_of_nonneg_right fractionBound
      (show 0≤Real.logb 2 (p:ℝ) by rw [ellBits]; exact div_nonneg lp.le lpos.le)).trans irregularCost
    rw [ellBits] at loss
    change fraction*(Q.L/l2) ≤ 0.001 at loss
    linarith only [loss,show fraction*(0.424*Q.L)/l2=0.424*(fraction*(Q.L/l2)) by ring]
  have countLoss : currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m/l2 ≤ 0.000424 := by
    have logp : Real.log p ≤ Real.logb 2 p := by
      rw [Real.logb,le_div_iff₀ lpos]
      exact mul_le_of_le_one_right (Real.log_natCast_nonneg p) (by linarith only [Real.log_two_lt_d9])
    have cost := Real.logb_le_logb_of_le one_lt_two (show 0<1+(m:ℝ)*Real.log p by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left logp mp.le) 1)
    have bound := (div_le_div_of_nonneg_right (add_le_add_left
      (add_le_add_left cost (Real.logb 2 (NonadditiveList.weightedWordCutoff p))) (Real.logb 2 p)) mp.le).trans countCost
    calc
      _ = 0.424*((Real.logb 2 (1+(m:ℝ)*Real.log p) +
          Real.logb 2 (NonadditiveList.weightedWordCutoff p)+Real.logb 2 p)/m) := by
        dsimp only [currentPerBlock,l2,Real.logb]
        ring
      _ ≤ 0.424 * 0.001 := mul_le_mul_of_nonneg_left bound (by norm_num)
      _ = _ := by norm_num
  have row := wide_record_lower A hm hn Q big wordCut lists R packed
  rw [←Q.L_eq] at row
  change 0.424*R.wordRate Q.l t - (currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m + fraction*(0.424*Q.L)) -
    1.07*t*Q.theta*R.errorRate Q.l t ≤ R.infoRate Q.l t at row
  have bitRow :=
    div_le_div_of_nonneg_right row lpos.le
  have qr : 1.07*t*W*R.errorRate Q.l t ≤ 0.985 :=
    (mul_le_mul_of_nonneg_left errUpper (show 0≤1.07*t*W by dsimp only [W]; exact mul_nonneg (mul_nonneg (by norm_num) ht.le) (div_nonneg (by linarith only [Q.rate,lp]) lpos.le))).trans errBudget
  have bitEq : (0.424*R.wordRate Q.l t - (currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m + fraction*(0.424*Q.L)) -
      1.07*t*Q.theta*R.errorRate Q.l t)/l2 =
      0.424*(R.wordRate Q.l t/l2)-currentPerBlock p m (NonadditiveList.weightedWordCutoff p)/m/l2-fraction*(0.424*Q.L)/l2-
      1.07*t*W*R.errorRate Q.l t := by dsimp only [W]; ring
  rw [bitEq] at bitRow
  have lower : 1.30 < R.infoRate Q.l t/l2 := by
    linarith only [bitRow,wordLower,irregular,countLoss,qr]
  linarith only [lower,infoUpper]
end Nonadditivity.DeterministicEntropy.Physical
