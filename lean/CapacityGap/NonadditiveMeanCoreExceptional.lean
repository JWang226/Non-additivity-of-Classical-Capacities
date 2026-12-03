import CapacityGap.NonadditiveMeanCore
import CapacityGap.TrialBounds

/-! The expected fraction of blocks failing the physical Schur rectangle
conditions vanishes along arbitrary increasing one-use dimensions. -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative PhysicalSprinkling
open scoped Classical Topology

private abbrev Mask (m : ℕ) := Fin m → Bool

/-- Markov's bound on the probability of completing an unusually large mask. -/
theorem completion_tail {m : ℕ} (C : Mask m → Finset (Fin m))
    {l : ℝ} (hl : l ∈ Set.Icc 0 1) {a : ℝ} (ha : 0 < a) :
    mean (fun b => if a < added C b then 1 else 0) l ≤ mean (added C) l / a := by
  calc
    _ ≤ mean (fun b => added C b / a) l := mean_mono hl fun b => by
      split_ifs with h
      · exact (one_le_div ha).2 h.le
      · exact div_nonneg (Nat.cast_nonneg _) ha.le
    _ = _ := by simp only [mean, mul_div_assoc, sum_div]

/-- The indicator refers to the same rectangle used in Schur recovery. -/
def irregular {m : ℕ} (p : ℕ) (C : Mask m → Finset (Fin m)) (b c : Mask m) : ℝ :=
  if RegularMasks.color (bits (C b)) c ∈ SchurRectangle.regular p m then 0 else 1

/-- The Chebyshev bound for uniformly inexpensive completions extends to
arbitrary completions by charging masks whose cost exceeds the cutoff. -/
theorem exceptional_rate {p m r : ℕ} (C : Mask m → Finset (Fin m))
    (inc : ∀ b, Collision.trueSites b ⊆ C b)
    (l t aQ aU : ℝ) (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hq : 0 < aQ) (hu : 0 < aU) (hL : 0 < Real.log (p : ℝ))
    (qroom : (48 : ℝ)/100*m + r + aQ ≤ (m : ℝ)*((1-l)*(1-t)))
    (uroom : ((m : ℝ)*((1-l)*t)+aU)*Real.log p ≤ (78 : ℝ)/10*m) :
    RegularMasks.joint l t (irregular p C) ≤
      m*((1-l)*(1-t))*(1-(1-l)*(1-t))/aQ^2 + m*((1-l)*t)*(1-(1-l)*t)/aU^2 +
        mean (added C) l / (r+1) := by
  let clipped (b : Mask m) := if (C b).card-(sites b).card ≤ r then C b else sites b
  have clInc (b) : sites b ⊆ clipped b := by dsimp [clipped]; split <;> simp_all [sites, Collision.trueSites]
  have clSize (b) : (clipped b).card-(sites b).card ≤ r := by
    dsimp [clipped]; split_ifs with h <;> simp_all
  have small := RegularMasks.exceptional_rate (p := p) clipped clInc clSize l t aQ aU
    hl ht hq hu hL qroom uroom
  change RegularMasks.joint l t (irregular p clipped) ≤ _ at small
  let rare (b : Mask m) : ℝ := if r < (C b).card-(sites b).card then 1 else 0
  have pt (b c : Mask m) : irregular p C b c ≤ irregular p clipped b c + rare b := by
    by_cases h : (C b).card-(sites b).card ≤ r
    · simp only [irregular, clipped, rare, if_pos h, if_neg (Nat.not_lt.mpr h), add_zero, le_refl]
    · have h' := lt_of_not_ge h
      simp only [rare, if_pos h', irregular]
      split_ifs <;> norm_num
  have tail : mean rare l ≤ mean (added C) l / (r+1) := by
    calc
      _ ≤ mean (fun b => added C b / (r+1)) l := mean_mono hl fun b => by
        dsimp only [rare]
        split_ifs with h
        · apply (one_le_div (by positivity : (0:ℝ)<r+1)).2
          change (r : ℝ) + 1 ≤ (((C b).card-(sites b).card : ℕ) : ℝ)
          exact_mod_cast (Nat.succ_le_of_lt h)
        · exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      _ = _ := by simp only [mean, mul_div_assoc, sum_div]
  have cmp := mean_mono hl fun b => mean_mono ht (pt b)
  have inner (b : Mask m) : mean (fun c => irregular p clipped b c + rare b) t =
      mean (irregular p clipped b) t + rare b := by
    rw [← TrialBounds.mean_const (N := m) t (rare b)]
    conv_lhs => simp only [TrialBounds.mean_const]
    simp only [mean, mul_add, Finset.sum_add_distrib]
  simp_rw [inner] at cmp
  change RegularMasks.joint l t (irregular p C) ≤ _ at cmp
  have split : mean (fun b => mean (irregular p clipped b) t + rare b) l =
      RegularMasks.joint l t (irregular p clipped) + mean rare l := by
    simp only [RegularMasks.joint, mean, mul_add, sum_add_distrib]
  rw [split] at cmp
  exact cmp.trans (add_le_add small tail)

/-- Regular blocks selected by the physical coloring at every blocklength. -/
def regularBlocks {m n : ℕ} (p : ℕ) (C : Mask m → Finset (Fin m)) (b c : Mask (n*m)) :
    Finset (Fin n) :=
  univ.filter fun j => RegularMasks.color (bits (C (LocalChart.sectionMask b j)))
    (LocalChart.sectionMask c j) ∈ SchurRectangle.regular p m

theorem exceptional_fraction {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : Mask m → Finset (Fin m)) (inc : ∀ b, Collision.trueSites b ⊆ C b)
    (l : ℝ) (hl : 0.49 ≤ l) (hl' : l ≤ 0.51) (large : 10^8 ≤ Real.log (p : ℝ))
    (cost : mean (added C) l ≤ Real.sqrt m) :
    let L := Real.log (p : ℝ)
    RegularMasks.joint l (15/L) (fun b c : Mask (n*m) => ((regularBlocks p C b c)ᶜ.card : ℝ)) / n ≤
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
  have one := exceptional_rate (p := p) C inc l t (m/1000) (m/(100*L))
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
  have htail : mean (added C) l / (((m/1000:ℕ):ℝ)+1) ≤ 1000/Real.sqrt m := by
    rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 mp)]
    calc
      _ ≤ Real.sqrt m * Real.sqrt m := mul_le_mul_of_nonneg_right cost (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [Real.mul_self_sqrt mp.le, mul_comm]; exact rge
  have count := BlockAveraging.exceptional_count (n := n) (irregular p C) l t _
    (one.trans (add_le_add (hvar.trans_eq algebra) htail))
  have eq (b c : Mask (n*m)) : ((regularBlocks p C b c)ᶜ.card : ℝ) =
      ∑ j : Fin n, irregular p C (BlockAveraging.rows n m b j) (BlockAveraging.rows n m c j) := by
    calc
      _ = ∑ j, if j∈(regularBlocks p C b c)ᶜ then (1:ℝ) else 0 := by
        rw [sum_boole, filter_mem_eq_inter, univ_inter]
      _ = _ := by
        apply sum_congr rfl
        intro j _
        simp only [mem_compl, regularBlocks, mem_filter, mem_univ, true_and, ite_not, irregular]
        rfl
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).2
  simpa only [eq, mul_comm (n:ℝ)] using count

open Filter

/-- At a fixed prime the exceptional fraction vanishes along every sequence
of growing dimensions, independently of the sequence of blocklengths. -/
theorem exceptional_cofinal {p : ℕ} (m n : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hn : ∀ i, 0 < n i) (C : ∀ i, Mask (m i) → Finset (Fin (m i)))
    (inc : ∀ i b, Collision.trueSites b ⊆ C i b)
    (l : ℝ) (hl : 0.49 ≤ l) (hl' : l ≤ 0.51) (large : 10^8 ≤ Real.log (p:ℝ))
    (cost : ∀ i, mean (added (C i)) l ≤ Real.sqrt (m i)) :
    Tendsto (fun i => RegularMasks.joint l (15/Real.log (p:ℝ)) (fun b c : Mask (n i*m i) =>
      ((regularBlocks p (C i) b c)ᶜ.card : ℝ))/(n i:ℝ)) atTop (𝓝 0) := by
  let L := Real.log (p:ℝ)
  have toInf : Tendsto (fun i => (m i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have rootLimit : Tendsto (fun i => (1000 : ℝ)/Real.sqrt (m i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp toInf)
  have upper := ((tendsto_const_div_atTop_nhds_zero_nat (1000000+10000*L^2)).comp hm).add rootLimit
  rw [zero_add] at upper
  have hL : 0<L := by dsimp [L]; linarith only [large]
  have ht : 15/L ∈ Set.Icc 0 1 := ⟨by positivity,
    by apply (div_le_iff₀ hL).2; dsimp [L]; linarith only [large]⟩
  have lp : l∈Set.Icc 0 1 := ⟨by linarith, by linarith⟩
  have nonneg {s : ℕ} {v : ℝ} (hv : v∈Set.Icc 0 1) (f : Mask s → ℝ) (hf : ∀ b, 0 ≤ f b) :
      0 ≤ mean f v := sum_nonneg fun b _ => mul_nonneg (prod_nonneg fun j _ => by
        cases b j <;> simp [bit, hv.1, sub_nonneg.mpr hv.2]) (hf b)
  refine squeeze_zero' (.of_forall fun i => div_nonneg (nonneg lp _ fun _ =>
    nonneg ht _ fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ upper
  filter_upwards [(tendsto_atTop.1 hm 1)] with i hi
  exact exceptional_fraction hi (hn i) (C i) (inc i) l hl hl' large (cost i)

end Nonadditivity.NonadditiveMeanCore
