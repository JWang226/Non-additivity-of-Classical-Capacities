import CapacityGap.SprinkledRecovery
import CapacityGap.BlockAveraging

/-! Explicit exceptional-block rates for the finite physical chart at every repeated blocklength. -/
noncomputable section
namespace Nonadditivity.PhysicalExceptional
open Finset MaskDerivative RegularMasks SprinkledGeometry SprinkledRecovery PhysicalSprinkling
open scoped Classical
variable {p g n : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)

/-- At a fixed prime a constant independent of both the one-use dimension and blocklength
bounds the exceptional probability by that constant divided by the one-use dimension. -/
theorem count (hg : 1000≤g) (l : ℝ) (hl : 0.49≤l) (hl' : l≤0.51) (large : 10^8≤Real.log (p:ℝ)) :
    let L := Real.log (p:ℝ)
    let m := 2*g^2
    joint l (15/L) (fun b c : Fin (n*m) → Bool => ((regularBlocks A.recoveryFrame b c)ᶜ.card:ℝ)) ≤
      (n:ℝ)*((1000000+10000*L^2)/(m:ℝ)) := by
  intro L m
  have hL : 0<L := by change 0<Real.log (p:ℝ); linarith
  let t := 15/L
  have ht : t∈Set.Icc 0 1 := ⟨by dsimp [t]; positivity,by dsimp [t]; apply (div_le_iff₀ hL).mpr; dsimp [L]; linarith⟩
  have tiny : t≤1/1000 := by dsimp [t]; apply (div_le_iff₀ hL).mpr; dsimp [L]; linarith
  have hl'' : l∈Set.Icc 0 1 := ⟨by linarith,by linarith⟩
  have gp : 1000≤(g:ℝ) := by exact_mod_cast hg
  have mdef : (m:ℝ)=2*(g:ℝ)^2 := by simp [m]
  have mp : 0<(m:ℝ) := by rw [mdef]; positivity
  have reserve : (2*g:ℝ) ≤ (m:ℝ)/1000 := by rw [mdef]; nlinarith only [mul_nonneg (sub_nonneg.mpr gp) (by positivity : 0≤(g:ℝ))]
  have qlower : 0.489≤(1-l)*(1-t) := by
    calc
      _ ≤ (0.49:ℝ)*(1-1/1000) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith only [hl']) (by linarith only [tiny]) (by norm_num) (by linarith only [hl'])
  have qroom : (48:ℝ)/100*m+((2*g:ℕ):ℝ)+(m:ℝ)/1000≤(m:ℝ)*((1-l)*(1-t)) := by
    push_cast
    linarith only [reserve,mp,mul_le_mul_of_nonneg_left qlower mp.le]
  have uroom : ((m:ℝ)*((1-l)*t)+(m:ℝ)/(100*L))*L≤78/10*(m:ℝ) := by
    calc
      _ = (m:ℝ)*((1-l)*15+1/100) := by dsimp [t]; field_simp [hL.ne']
      _ ≤ _ := by rw [mul_comm (78/10:ℝ)]; apply mul_le_mul_of_nonneg_left _ mp.le; linarith only [hl]
  let bad (b c : Fin m → Bool) : ℝ := if RegularMasks.color (bits (A.C b)) c∈SchurRectangle.regular p m then 0 else 1
  have size (b) : (A.C b).card-(sites b).card≤2*g := by
    have h : (A.C b).card < (sites b).card+2*g := A.cost b
    omega
  have one := exceptional_rate A.C A.contains (r:=2*g) size
    l t ((m:ℝ)/1000) ((m:ℝ)/(100*L)) hl'' ht (by positivity) (by positivity) hL qroom uroom
  have product (a b : ℝ) (ha : a∈Set.Icc 0 1) (hb : b∈Set.Icc 0 1) :
      (m:ℝ)*(a*b)*(1-a*b)≤m := by
    have z := mul_nonneg ha.1 hb.1
    have z' := mul_le_one₀ ha.2 hb.1 hb.2
    calc
      _ ≤ (m:ℝ)*(a*b)*1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg mp.le z)
      _ ≤ _ := by rw [mul_one]; simpa using mul_le_mul_of_nonneg_left z' mp.le
  have hlc : 1-l∈Set.Icc 0 1 := ⟨by linarith only [hl'],by linarith only [hl]⟩
  have htc : 1-t∈Set.Icc 0 1 := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have rate : joint l t bad ≤ (1000000+10000*L^2)/(m:ℝ) := by
    apply one.trans
    dsimp only
    calc
      _ ≤ (m:ℝ)/((m:ℝ)/1000)^2+(m:ℝ)/((m:ℝ)/(100*L))^2 :=
        add_le_add (div_le_div_of_nonneg_right (product _ _ hlc htc) (sq_nonneg _))
          (div_le_div_of_nonneg_right (product _ _ hlc ht) (sq_nonneg _))
      _ = _ := by field_simp [hL.ne',mp.ne']; ring
  have count := BlockAveraging.exceptional_count (n:=n) bad l t _ rate
  have eq (b c : Fin (n*m) → Bool) :
      ((regularBlocks A.recoveryFrame b c)ᶜ.card:ℝ) = ∑ j : Fin n,bad (BlockAveraging.rows n m b j) (BlockAveraging.rows n m c j) := by
    calc
      _ = ∑ j,if j∈(regularBlocks A.recoveryFrame b c)ᶜ then (1:ℝ) else 0 := by rw [Finset.sum_boole,filter_mem_eq_inter,univ_inter]
      _ = _ := by
        apply sum_congr rfl
        intro j _
        simp only [mem_compl,regularBlocks,mem_filter,mem_univ,true_and,ite_not,bad]
        rfl
  simpa only [eq] using count

/-- The same error bound controls the expected fraction even as the blocklength varies. -/
theorem fraction (hg : 1000≤g) (hn : 0<n) (l : ℝ) (hl : 0.49≤l) (hl' : l≤0.51)
    (large : 10^8≤Real.log (p:ℝ)) :
    let L := Real.log (p:ℝ)
    let m := 2*g^2
    joint l (15/L) (fun b c : Fin (n*m) → Bool => ((regularBlocks A.recoveryFrame b c)ᶜ.card:ℝ))/(n:ℝ) ≤
      (1000000+10000*L^2)/(m:ℝ) := by
  intro L m
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : 0<(n:ℝ))).mpr
  simpa only [mul_comm (n:ℝ)] using count (n:=n) A hg l hl hl' large

open Filter Topology

theorem cofinal_dimension (g : ℕ → ℕ) (hg : ∀ i,i+1≤g i) :
    Tendsto (fun i => 2*(g i)^2) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop k] with i hi
  have pos : 1≤g i := by have := hg i; omega
  have sq : g i ≤ (g i)^2 := le_self_pow₀ pos (by decide)
  have h := hg i
  omega

/-- Along any cofinal chart sequence the exceptional fraction tends to zero,
regardless of how its individual signal blocklengths are chosen. -/
theorem cofinal {p : ℕ} [Fact p.Prime] (k n : ℕ → ℕ) (A : ∀ i,LocalChart.Chart p (k i))
    (hk : ∀ i,i+1≤k i) (hn : ∀ i,0<n i) (l : ℝ) (hl : 0.49≤l) (hl' : l≤0.51)
    (large : 10^8≤Real.log (p:ℝ)) :
    Tendsto (fun i => joint l (15/Real.log (p:ℝ)) (fun b c : Fin (n i*(2*(k i)^2)) → Bool =>
      ((regularBlocks (A i).recoveryFrame b c)ᶜ.card:ℝ))/(n i:ℝ)) atTop (𝓝 0) := by
  let L := Real.log (p:ℝ)
  let C := 1000000+10000*L^2
  have upper := (tendsto_const_div_atTop_nhds_zero_nat C).comp (cofinal_dimension k hk)
  have hL : 0<L := by dsimp [L]; linarith only [large]
  have tpos : 15/L∈Set.Icc 0 1 := ⟨by positivity,by apply (div_le_iff₀ hL).mpr; dsimp [L]; linarith only [large]⟩
  have lpos : l∈Set.Icc 0 1 := ⟨by linarith only [hl],by linarith only [hl']⟩
  have mean0 {s : ℕ} {l : ℝ} (h : l∈Set.Icc 0 1) (f : (Fin s → Bool)→ℝ) (hf : ∀ a,0≤f a) : 0≤mean f l :=
    sum_nonneg (fun a _ => mul_nonneg (prod_nonneg fun i _ => by cases hh : a i <;> simp [bit,h.1,sub_nonneg.mpr h.2]) (hf a))
  refine squeeze_zero' (Eventually.of_forall (fun i => div_nonneg (mean0 lpos _ fun b =>
    mean0 tpos _ (fun c => Nat.cast_nonneg _)) (Nat.cast_nonneg _))) ?_ upper
  filter_upwards [eventually_ge_atTop 1000] with i hi
  exact fraction (A i) (by have := hk i; omega) (hn i) l hl hl' large

end Nonadditivity.PhysicalExceptional
