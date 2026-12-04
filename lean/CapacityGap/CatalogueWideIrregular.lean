import CapacityGap.IntegratedRecovery
import CapacityGap.NonadditiveMeanCore
import CapacityGap.MemoryBudget
import CapacityGap.QualitativeWideParameters
import CapacityGap.WeightedRegularMask

/-! Toss the restoration coins on the originally omitted sites. The two
resulting counts have exact Bernoulli marginals, and subsequent completion
removes at most as many queries as there are completion sites. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative Finset SchurRectangle MaskCounts
open scoped Classical Matrix
private abbrev Mask (m : ℕ) := Fin m → Bool

private def irregularMask {m : ℕ} (C : Mask m → Finset (Fin m)) (t : ℝ) (b c : Mask m) : ℝ :=
  let a := RegularMasks.color (bits (C b)) c
  if 0.47*(m:ℝ) ≤ (positions a 2).card ∧ ((positions a 1).card:ℝ) ≤ 0.501*t*m then 0 else 1

private theorem local_irregular {m : ℕ} (hm : 0 < m) (C : Mask m → Finset (Fin m))
    (inc : ∀ b, sites b ⊆ C b) {l t : ℝ} (hl : l ∈ Set.Icc (1/2) 0.5001)
    (ht : 0 < t) (small : t ≤ 0.045) (cost : mean (NonadditiveMeanCore.added C) l ≤ Real.sqrt m) :
    RegularMasks.joint l t (irregularMask C t) ≤ 200/Real.sqrt m+10^6/(t*m) := by
  let M : ℝ := m
  have mp : 0 < M := Nat.cast_pos.mpr hm
  let q := (1-l)*(1-t)
  let u := (1-l)*t
  have hl' : l ∈ Set.Icc 0 1 := ⟨by linarith only [hl.1], by linarith only [hl.2]⟩
  have ht' : t ∈ Set.Icc 0 1 := ⟨ht.le,by linarith only [small]⟩
  have qpos : q ∈ Set.Icc 0 1 := ⟨mul_nonneg (sub_nonneg.mpr hl'.2) (sub_nonneg.mpr ht'.2),
    mul_le_one₀ (by linarith only [hl'.1]) (sub_nonneg.mpr ht'.2) (by linarith only [ht'.1])⟩
  have upos : u ∈ Set.Icc 0 1 := ⟨mul_nonneg (sub_nonneg.mpr hl'.2) ht.le,
    mul_le_one₀ (by linarith only [hl'.1]) ht.le ht'.2⟩
  have qroom : 0.477 ≤ q := by
    dsimp [q]
    have := mul_le_mul (show 0.4999 ≤ 1-l by linarith only [hl.2])
      (show 0.955 ≤ 1-t by linarith only [small]) (by norm_num) (by linarith only [hl.2])
    linarith only [this]
  have uroom : u ≤ 0.5*t := mul_le_mul_of_nonneg_right (by linarith only [hl.1]) ht.le
  let Q (b : Mask m) : ℝ := if 0.002*M ≤ |count b-M*q| then 1 else 0
  let U (b : Mask m) : ℝ := if 0.001*t*M ≤ |count b-M*u| then 1 else 0
  let D (b : Mask m) := NonadditiveMeanCore.added C b/(0.005*M)
  have markov (b : Mask m) : 0 ≤ D b := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have point (b c : Mask m) : irregularMask C t b c ≤
      Q (RegularMasks.query b c)+U (RegularMasks.added b c)+D b := by
    have qn : 0 ≤ Q (RegularMasks.query b c) := by dsimp [Q]; split <;> norm_num
    have un : 0 ≤ U (RegularMasks.added b c) := by dsimp [U]; split <;> norm_num
    have one : irregularMask C t b c ≤ 1 := by dsimp [irregularMask]; split <;> norm_num
    by_cases qr : 0.002*M ≤ |count (RegularMasks.query b c)-M*q|
    · rw [show Q (RegularMasks.query b c)=1 by simp [Q,qr]]
      linarith only [one,un,markov b]
    by_cases ur : 0.001*t*M ≤ |count (RegularMasks.added b c)-M*u|
    · rw [show U (RegularMasks.added b c)=1 by simp [U,ur]]
      linarith only [one,qn,markov b]
    by_cases completion : 0.005*M ≤ NonadditiveMeanCore.added C b
    · have dge : 1 ≤ D b := (one_le_div (by positivity : 0 < 0.005*M)).mpr completion
      linarith only [one,qn,un,dge]
    have actual := RegularMasks.counts b c (C b) (inc b)
    have low : 0.47*M ≤ count (RegularMasks.query (bits (C b)) c) := by
      have after : count (RegularMasks.query b c)-NonadditiveMeanCore.added C b ≤
        count (RegularMasks.query (bits (C b)) c) := actual.1
      linarith only [after,(abs_lt.mp (lt_of_not_ge qr)).1,
        lt_of_not_ge completion,mul_le_mul_of_nonneg_left qroom mp.le]
    have high : count (RegularMasks.added (bits (C b)) c) ≤ 0.501*t*M := by
      linarith only [actual.2,(abs_lt.mp (lt_of_not_ge ur)).2,mul_le_mul_of_nonneg_left uroom mp.le]
    have good : irregularMask C t b c = 0 := by
      apply if_pos
      rw [RegularMasks.positions_query,RegularMasks.positions_added]
      exact ⟨by simpa only [count_eq_card,sites] using low, by simpa only [count_eq_card,sites] using high⟩
    rw [good]
    linarith only [qn,un,markov b]
  have tailQ : mean Q q ≤ 62500/M := by
    have raw := MaskCounts.tail (m:=m) qpos (show 0 < 0.002*M by positivity)
    change (0.002*M)^2*mean Q q ≤ M*q*(1-q) at raw
    have variance : M*q*(1-q) ≤ M/4 := by nlinarith only [mul_nonneg mp.le (sq_nonneg (q-0.5))]
    calc
      _ ≤ (M/4)/(0.002*M)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [raw,variance])
      _ = _ := by field_simp; ring
  have tailU : mean U u ≤ 500000/(t*M) := by
    have raw := MaskCounts.tail (m:=m) upos (show 0 < 0.001*t*M by positivity)
    change (0.001*t*M)^2*mean U u ≤ M*u*(1-u) at raw
    have variance : M*u*(1-u) ≤ M*(0.5*t) :=
      (mul_le_of_le_one_right (mul_nonneg mp.le upos.1) (by linarith only [upos.1])).trans
        (mul_le_mul_of_nonneg_left uroom mp.le)
    calc
      _ ≤ (M*(0.5*t))/(0.001*t*M)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [raw,variance])
      _ = _ := by field_simp; ring
  have completion : mean D l ≤ 200/Real.sqrt m := by
    have repr : mean D l = mean (NonadditiveMeanCore.added C) l/(0.005*M) := by
      simp only [D,mean,mul_div_assoc,Finset.sum_div]
    rw [repr]
    apply (div_le_div_of_nonneg_right cost (by positivity)).trans_eq
    field_simp [mp.ne',(Real.sqrt_pos.mpr mp).ne']
    nlinarith only [Real.sq_sqrt mp.le]
  have summ := MemoryBudget.mean_le hl' fun b => MemoryBudget.mean_le ht' (point b)
  change RegularMasks.joint l t (irregularMask C t) ≤
    RegularMasks.joint l t (fun b c => Q (RegularMasks.query b c)+U (RegularMasks.added b c)+D b) at summ
  rw [IntegratedRecovery.joint_add,IntegratedRecovery.joint_add] at summ
  have cq : RegularMasks.joint l t (fun b c => Q (RegularMasks.query b c)) = mean Q q :=
    RegularMasks.query_law Q l t
  have cu : RegularMasks.joint l t (fun b c => U (RegularMasks.added b c)) = mean U u :=
    RegularMasks.added_law U l t
  have cd : RegularMasks.joint l t (fun b (_ : Mask m) => D b) = mean D l := by
    simp only [RegularMasks.joint,mean,← sum_mul,MaskCounts.normalized,one_mul]
  rw [cq,cu,cd] at summ
  have combine : 62500/M+500000/(t*M) ≤ 10^6/(t*M) := by
    field_simp [mp.ne',ht.ne']
    nlinarith only [small,mp.le, mul_le_mul_of_nonneg_right small mp.le]
  linarith only [summ,tailQ,tailU,completion,combine]

/-- Chebyshev for the two exact first-stage marginals and Markov for the
completion count, averaged over an arbitrary heterogeneous block sequence. -/
theorem wide_irregular_fraction {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
    (hm : 0<m) (hn : 0<n) (Q : QualitativeParameters.Bounds p) (big : 336 ≤ Q.L)
    (cost : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m) :
    let t := 15/Q.L
    RegularMasks.joint Q.l t (fun b c => ((currentRegularBlocks A t b c)ᶜ.card:ℝ))/(n:ℝ) ≤
      200/Real.sqrt m+10^6/(t*m) := by
  intro t
  have lp : 0<Q.L := by linarith only [big]
  have tp : 0<t := div_pos (by norm_num) lp
  have ts : t≤0.045 := (div_le_iff₀ lp).mpr (by linarith only [big])
  have prm := QualitativeParameters.wide_channel_parameters Q big
  let bad j := irregularMask (A j).C t
  let total := fun b c => ∑ j : Fin n, bad j (sectionMask b j) (sectionMask c j)
  have count (b c : Mask (n*m)) : (↑(currentRegularBlocks A t b c)ᶜ.card : ℝ) = total b c := by
    rw [show ((currentRegularBlocks A t b c)ᶜ.card:ℝ) =
      ∑ j, if j∈(currentRegularBlocks A t b c)ᶜ then (1:ℝ) else 0 from by
        rw [sum_boole,filter_mem_eq_inter,univ_inter]]
    apply sum_congr rfl
    intro j _
    simp only [bad,irregularMask,currentRegularBlocks,mem_compl,mem_filter,mem_univ,true_and,ite_not]
    rfl
  have commute {k : ℕ} (v : ℝ) (g : Fin n → Mask k → ℝ) :
      mean (fun b => ∑ j, g j b) v = ∑ j, mean (g j) v := by
    simp only [mean,mul_sum]; rw [sum_comm]
  have sumLaw : RegularMasks.joint Q.l t total = ∑ j, RegularMasks.joint Q.l t (bad j) := by
    dsimp only [RegularMasks.joint,total]
    simp_rw [commute]
    apply sum_congr rfl
    intro j _
    exact BlockAveraging.joint_marginal (bad j) j Q.l t
  simp_rw [count]
  rw [sumLaw,div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)]
  calc
    _ ≤ ∑ _ : Fin n, (200/Real.sqrt m+10^6/(t*m)) := sum_le_sum fun j _ =>
      local_irregular hm (A j).C (A j).contains ⟨prm.1,prm.2.1⟩ tp ts (cost j)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end Nonadditivity.DeterministicEntropy.Physical
