import CapacityGap.CurrentWeightedNet

/-! Every conditional law and every Schur core are quantified inside the
event for a single sampled alternating form. -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm Filter Topology
open scoped Classical

private def badMaps (p b q k : ℕ) [Fact p.Prime]
    [Fintype ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p))] :
    Finset ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p)) :=
  univ.filter fun A => ¬ WeightedRecovers (fun i x => A x i) p (p^k)

private theorem bad_maps_bound (p b q k : ℕ) [Fact p.Prime]
    [Fintype ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p))] :
    ((badMaps p b q k).card:ℝ) / Fintype.card ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p))
      ≤ ((2:ℝ)^(2*p))^q * ((p:ℝ)^b)^k * ((((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹)^k := by
  classical
  let V := Fin b → ZMod p
  let M := V →ₗ[ZMod p] (Fin q → ZMod p)
  let P := (Fin q → RoundedRow p) × (Fin k → V)
  let U (z : P) : Finset M := if LinearIndependent (ZMod p) z.2 then
    univ.filter (fun A : M => ∀ j, A (z.2 j) ∈ heavyAnswers z.1) else ∅
  let T : ℝ := (((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹
  have cover : badMaps p b q k ⊆ univ.biUnion U := by
    intro A hA
    have fail := (mem_filter.mp hA).2
    unfold WeightedRecovers at fail
    push Not at fail
    obtain ⟨ν,lo,mass,many⟩ := fail
    choose s dom using fun i => rounded_exists (ν i) (lo i) (mass i)
    conv at many => lhs; rw [← ZMod.card p]
    obtain ⟨x,ind,heavy⟩ := ListRecovery.independent_words (K:=ZMod p) _ k many
    apply mem_biUnion.mpr
    refine ⟨(s,x),mem_univ _,?_⟩
    simp only [U,ind,↓reduceIte,mem_filter,mem_univ,true_and]
    exact fun j => heavy_contains lo dom (A (x j)) ((mem_filter.mp (heavy j)).2)
  have tail (z : P) : ((U z).card:ℝ) / Fintype.card M ≤ T^k := by
    dsimp only [U]
    split_ifs with ind
    · rw [ListRecovery.independent_images z.2 ind (heavyAnswers z.1)]
      exact pow_le_pow_left₀ (by positivity) (heavy_fraction z.1) _
    · simp only [card_empty,Nat.cast_zero,zero_div]
      dsimp [T]; positivity
  have choices : (Fintype.card P:ℝ) ≤ ((2:ℝ)^(2*p))^q*((p:ℝ)^b)^k := by
    simp only [P,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_mul,Nat.cast_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast rounded_card p
  calc
    _ ≤ ((∑ z : P, (U z).card : ℕ):ℝ) / Fintype.card M := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ = ∑ z : P, ((U z).card:ℝ) / Fintype.card M := by rw [Nat.cast_sum,sum_div]
    _ ≤ ∑ _z : P, T^k := sum_le_sum fun z _ => tail z
    _ = (Fintype.card P:ℝ)*T^k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right choices (by dsimp [T]; positivity)

private theorem weighted_exponent {p b q k m : ℕ}
    (hp : 0 < (p:ℝ)) (big : 336 ≤ Real.log (p:ℝ))
    (rows : 0.47*(m:ℝ) ≤ q) (cols : (b:ℝ)*Real.log p ≤ 7.515*m)
    (rank : 200*(p:ℝ) ≤ (k:ℝ)*Real.log p) :
    ((2:ℝ)^(2*p))^q * ((p:ℝ)^b)^k * ((((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹)^k ≤
      Real.exp (-(p:ℝ)*m/8) := by
  have colq : (b:ℝ)*Real.log p ≤ 16*q := by linarith only [rows,cols,Nat.cast_nonneg (α:=ℝ) m]
  have defect : 0.02*((q:ℝ)*Real.log p) ≤ 0.07*((q:ℝ)*Real.log p)-b*Real.log p := by
    linarith only [colq,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) q),
      Nat.cast_nonneg (α:=ℝ) q]
  have final : (q:ℝ)*(2*p)*Real.log 2 + k*(b*Real.log (p:ℝ)) -
      k*(0.07*((q:ℝ)*Real.log p)) ≤ -(p:ℝ)*m/8 := by
    have G := mul_le_mul_of_nonneg_left defect (Nat.cast_nonneg (α:=ℝ) k)
    have H := mul_le_mul_of_nonneg_right rank (Nat.cast_nonneg (α:=ℝ) q)
    have V := mul_le_mul_of_nonneg_right rows hp.le
    have L := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (show 0 ≤ (q:ℝ)*p by positivity)
    nlinarith only [G,H,V,L,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp]
  repeat first | rw [Real.log_mul (by positivity) (by positivity)] | rw [Real.log_pow] |
    rw [Real.log_inv] | rw [Real.log_rpow hp]
  push_cast
  linarith only [final]

/-- The independent-image estimate transfers to the actual Schur correction,
including when the other entries of the form have been revealed. -/
theorem weighted_color_fraction {p m : ℕ} [Fact p.Prime] (a : Fin m → Fin 4)
    (big : 336 ≤ Real.log (p:ℝ)) (rows : 0.47*(m:ℝ) ≤ (positions a 2).card)
    (cols : ((positions a 1).card:ℝ)*Real.log p ≤ 7.515*m) :
    ((univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)).card:ℝ) /
      Fintype.card (UpperPairs (Fin m) → ZMod p) ≤ Real.exp (-(p:ℝ)*m/8) := by
  classical
  let K := ZMod p
  let X := scheme K a
  let V := Fin X.added → K
  letI : Fintype (V →ₗ[K] (Fin X.queries → K)) :=
    Fintype.ofEquiv (Matrix (Fin X.queries) (Fin X.added) K) Matrix.toLin'.toEquiv
  let E := badMaps p X.added X.queries (weightedRankCutoff p)
  have corrected (J : UpperPairs (Fin m) → ZMod p) :
      ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J =
        residual J (positions a 2) (positions a 1) (positions a 0) := scheme_correct a J
  have equal : (univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)) =
      univ.filter fun J => (ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J).toLin' ∈ E := by
    ext J
    simp only [mem_filter,mem_univ,true_and,E,badMaps,corrected,weightedWordCutoff]
    rfl
  rw [equal,ListRecovery.corrected_fraction]
  apply (bad_maps_bound p X.added X.queries (weightedRankCutoff p)).trans
  apply weighted_exponent (by exact_mod_cast (Fact.out : p.Prime).pos) big rows cols
  exact (div_le_iff₀ (by linarith : 0 < Real.log (p:ℝ))).mp (Nat.le_ceil _)

/-- The schedule can select the core and the two disjoint coordinate sets
after seeing the form. The bound holds simultaneously for all such choices. -/
theorem weighted_exceptional_fraction (p m : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    ((weightedExceptional p m).card:ℝ) / Fintype.card (UpperPairs (Fin m) → ZMod p) ≤
      Real.exp (-10*(m:ℝ)) := by
  let P (a : Fin m → Fin 4) := 0.47*(m:ℝ) ≤ (positions a 2).card ∧
      ((positions a 1).card:ℝ)*Real.log p ≤ 7.515*m
  let goodSizes := univ.filter P
  let bad (a : Fin m → Fin 4) := univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)
  let total : ℝ := Fintype.card (UpperPairs (Fin m) → ZMod p)
  have cover : weightedExceptional p m ⊆ goodSizes.biUnion bad := by
    intro J hJ
    by_contra outside
    apply (mem_filter.mp hJ).2
    intro a hq hb _
    by_contra fail
    exact outside (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _, hq, hb⟩,
      mem_filter.mpr ⟨mem_univ _,fail⟩⟩)
  calc
    _ ≤ ((∑ a ∈ goodSizes, (bad a).card : ℕ):ℝ)/total := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ = ∑ a ∈ goodSizes, ((bad a).card:ℝ)/total := by rw [Nat.cast_sum,sum_div]
    _ ≤ ∑ _a ∈ goodSizes, Real.exp (-(p:ℝ)*m/8) := by
      apply sum_le_sum
      intro a h
      obtain ⟨rows,cols⟩ := (mem_filter.mp h).2
      exact weighted_color_fraction a big rows cols
    _ ≤ (4:ℝ)^m*Real.exp (-(p:ℝ)*m/8) := by
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast goodSizes.card_le_univ.trans (by simp : Fintype.card (Fin m → Fin 4) ≤ 4^m)
    _ ≤ _ := by
      have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have p100 : 100 ≤ (p:ℝ) := by linarith only [big,Real.log_le_sub_one_of_pos hp]
      rw [←Real.exp_log (by norm_num : (0:ℝ)<4),←Real.exp_nat_mul,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have budget : Real.log 4 - (p:ℝ)/8 ≤ -10 := by
        rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
        linarith only [p100,Real.log_two_lt_d9]
      linarith only [mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α:=ℝ) m)]

theorem weighted_exceptional_tendsto (p : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    Tendsto (fun m => ((weightedExceptional p m).card:ℝ) /
      Fintype.card (UpperPairs (Fin m) → ZMod p)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) (fun m => weighted_exceptional_fraction p m big)
  have rate : Real.exp (-10:ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simpa only [mul_comm (-10:ℝ),Real.exp_nat_mul] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-10)).le rate

end Nonadditivity.NonadditiveList
