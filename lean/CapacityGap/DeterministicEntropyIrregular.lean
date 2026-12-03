import CapacityGap.DeterministicEntropyRows

/-! Finite expected irregular-block costs for independent local completion
rules. A stronger regularity event already controlled by the existing
Chebyshev estimate implies the two row-count cutoffs needed by decoding. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling MaskDerivative Finset RegularMasks NonadditiveMeanCore
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem one_irregular (hm : 0 < m)
    (C : (Fin m → Bool) → Finset (Fin m)) (inc : ∀ b, Collision.trueSites b ⊆ C b)
    (l : ℝ) (hl : 0.49 ≤ l) (hl' : l ≤ 0.51) (large : 10^8 ≤ Real.log (p : ℝ))
    (cost : mean (NonadditiveMeanCore.added C) l ≤ Real.sqrt m) :
    let L := Real.log (p : ℝ)
    joint l (15/L) (irregular p C) ≤
      (1000000+10000*L^2)/m + 1000/Real.sqrt m := by
  intro L
  have hL : 0<L := by change 0<Real.log (p:ℝ); linarith
  let t := 15/L
  have ht : t∈Set.Icc 0 1 := ⟨by dsimp [t]; positivity,
    by dsimp [t]; apply (div_le_iff₀ hL).mpr; dsimp [L]; linarith⟩
  have tiny : t≤1/1000 := by dsimp [t]; apply (div_le_iff₀ hL).mpr; dsimp [L]; linarith
  have lp : l∈Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have rlow : (m/1000 : ℕ) * 1000 ≤ m := Nat.div_mul_le_self _ _
  have rhigh : m ≤ ((m/1000 : ℕ)+1)*1000 := by omega
  have rle : ((m/1000 : ℕ) : ℝ) ≤ m/1000 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000)).2
    exact_mod_cast rlow
  have rge : (m : ℝ) ≤ (((m/1000 : ℕ):ℝ)+1)*1000 := by exact_mod_cast rhigh
  have qlower : 0.489 ≤ (1-l)*(1-t) := by
    calc
      _ ≤ (0.49:ℝ)*(1-1/1000) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith only [hl']) (by linarith only [tiny]) (by norm_num) (by linarith only [hl'])
  have qroom : (48:ℝ)/100*m + ((m/1000:ℕ):ℝ) + (m:ℝ)/1000 ≤ (m:ℝ)*((1-l)*(1-t)) := by
    linarith only [rle, mp, mul_le_mul_of_nonneg_left qlower mp.le]
  have uroom : ((m:ℝ)*((1-l)*t)+(m:ℝ)/(100*L))*L ≤ 78/10*(m:ℝ) := by
    calc
      _ = (m:ℝ)*((1-l)*15+1/100) := by dsimp [t]; field_simp [hL.ne']
      _ ≤ _ := by rw [mul_comm (78/10:ℝ)]; apply mul_le_mul_of_nonneg_left _ mp.le; linarith only [hl]
  have one := NonadditiveMeanCore.exceptional_rate (p := p) C inc l t (m/1000) (m/(100*L))
    lp ht (by positivity) (by positivity) hL qroom uroom
  have var (v : ℝ) (hv : v ∈ Set.Icc 0 1) : (m:ℝ)*v*(1-v) ≤ m := by
    calc
      _ ≤ (m:ℝ)*v*1 := mul_le_mul_of_nonneg_left (by linarith [hv.1]) (mul_nonneg mp.le hv.1)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hv.2 mp.le
  have interval (v : ℝ) (hv : v ∈ Set.Icc 0 1) : (1-l)*v ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr lp.2) hv.1, mul_le_one₀ (by linarith only [hl]) hv.1 hv.2⟩
  have hq := interval (1-t) ⟨sub_nonneg.mpr ht.2, by linarith only [ht.1]⟩
  have hvar := add_le_add (div_le_div_of_nonneg_right (var _ hq) (sq_nonneg ((m:ℝ)/1000)))
    (div_le_div_of_nonneg_right (var _ (interval t ht)) (sq_nonneg ((m:ℝ)/(100*L))))
  have algebra : (m:ℝ)/((m:ℝ)/1000)^2 + m/((m:ℝ)/(100*L))^2 = (1000000+10000*L^2)/m := by
    field_simp [hL.ne', mp.ne']
    ring
  have htail : mean (NonadditiveMeanCore.added C) l / (((m/1000:ℕ):ℝ)+1) ≤ 1000/Real.sqrt m := by
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 mp)]
    calc
      _ ≤ Real.sqrt m * Real.sqrt m := mul_le_mul_of_nonneg_right cost (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [Real.mul_self_sqrt mp.le, mul_comm]; exact rge
  exact one.trans (add_le_add (hvar.trans_eq algebra) htail)

theorem irregular_fraction (A : Fin n → RecoveryFrame p m) (hm : 0 < m) (hn : 0 < n)
    (Q : QualitativeParameters.Bounds p) (big : 10^8 ≤ Q.L)
    (cost : ∀ j, mean (NonadditiveMeanCore.added (A j).C) Q.l ≤ Real.sqrt m) :
    let t := 15/Q.L
    joint Q.l t (fun b c => ((regularBlocks A t b c)ᶜ.card:ℝ))/(n:ℝ) ≤
      (1000000+10000*Q.L^2)/m + 1000/Real.sqrt m := by
  intro t
  have lp : 0<Q.L := by linarith only [big]
  have hl : Q.l∈Set.Icc 0 1 := ⟨by linarith only [Q.retention_lo],by linarith only [Q.retention_hi]⟩
  have ht : t∈Set.Icc 0 1 := ⟨div_nonneg (by norm_num) lp.le,
    (div_le_one lp).mpr (by linarith only [big])⟩
  let bad (j : Fin n) := irregular p (A j).C
  let bound : ℝ := (1000000+10000*Q.L^2)/m + 1000/Real.sqrt m
  have localRate j : joint Q.l t (bad j) ≤ bound := by
    simpa only [←Q.L_eq] using one_irregular (p:=p) hm (A j).C (A j).contains Q.l
      Q.retention_lo Q.retention_hi (Q.L_eq ▸ big) (cost j)
  have shape (b c : Fin (n*m) → Bool) (j : Fin n)
      (h : color A b c j ∈ SchurRectangle.regular p m) : j ∈ regularBlocks A t b c := by
    obtain ⟨hq,hb⟩ := (mem_filter.mp h).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · change (m:ℝ)/4 ≤ ((SchurRectangle.positions (color A b c j) 2).card:ℝ)
      linarith only [hq,Nat.cast_nonneg (α:=ℝ) m]
    · change ((SchurRectangle.positions (color A b c j) 1).card:ℝ) ≤ 2*(15/Q.L)*m
      rw [show 2*(15/Q.L)*(m:ℝ) = 30*m/Q.L by ring]
      apply (le_div_iff₀ lp).mpr
      rw [Q.L_eq]
      linarith only [hb,Nat.cast_nonneg (α:=ℝ) m]
  let total := fun b c => ∑ j : Fin n, bad j (sectionMask b j) (sectionMask c j)
  have point (b c : Fin (n*m) → Bool) : ((regularBlocks A t b c)ᶜ.card:ℝ) ≤ total b c := by
    rw [show ((regularBlocks A t b c)ᶜ.card:ℝ) =
      ∑ j, if j∈(regularBlocks A t b c)ᶜ then (1:ℝ) else 0 from by
        rw [sum_boole,filter_mem_eq_inter,univ_inter]]
    apply sum_le_sum
    intro j _
    change _ ≤ if color A b c j ∈ SchurRectangle.regular p m then 0 else 1
    split_ifs with inside localh localh
    · exact False.elim ((mem_compl.mp inside) (shape b c j localh))
    all_goals norm_num
  have compare := MemoryBudget.mean_le hl fun b => MemoryBudget.mean_le ht (point b)
  have commute {k : ℕ} (v : ℝ) (f : Fin n → (Fin k → Bool) → ℝ) :
      mean (fun b => ∑ j, f j b) v = ∑ j, mean (f j) v := by
    simp only [mean,mul_sum]
    rw [sum_comm]
  have sumLaw : joint Q.l t total = ∑ j, joint Q.l t (bad j) := by
    dsimp only [joint,total]
    simp_rw [commute]
    apply sum_congr rfl
    intro j _
    exact BlockAveraging.joint_marginal (bad j) j Q.l t
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : 0<(n:ℝ))).mpr
  calc
    _ ≤ joint Q.l t total := compare
    _ = _ := sumLaw
    _ ≤ ∑ _ : Fin n, bound := sum_le_sum fun j _ => localRate j
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end Nonadditivity.DeterministicEntropy.Physical
