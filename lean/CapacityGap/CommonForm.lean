import CapacityGap.ChartCore
import CapacityGap.PrincipalMinor
import CapacityGap.UniformRadial
import CapacityGap.SchurRectangle
import CapacityGap.CoreCompletion
import CapacityGap.PhysicalWeyl

/-! One choice of form satisfying the finite all-mask and all-use estimates. -/
noncomputable section
namespace Nonadditivity.CommonForm
open Finset RandomForm
open scoped Classical Matrix ComplexOrder

private theorem mass_lt_one (p k : ℕ) (hp : 512 ≤ p) (hk : 0 < k) :
    let m := 2*k^2
    ((m+1:ℕ):ℝ)/(p:ℝ)^m + (4:ℝ)^m*Real.exp (-10*(m:ℝ)) +
      (8:ℝ)^m/(p:ℝ)^(k*k) + ((p:ℝ)+1)/(p:ℝ)^2 < 1 := by
  dsimp only
  let m := 2*k^2
  have hm : 0 < m := by dsimp [m]; positivity
  have hp' : (512:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have powSmall {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) (hn : 0<n) : x^n ≤ 1/4 :=
    (pow_le_of_le_one hx (by linarith) hn.ne').trans hx'
  have hrad : ((m+1:ℕ):ℝ)/(p:ℝ)^m ≤ 1/4 := by
    calc
      _ ≤ (2:ℝ)^m/(p:ℝ)^m := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast m.lt_two_pow_self.succ_le
      _ = _ := (div_pow ..).symm
      _ ≤ _ := powSmall (by positivity) (by rw [div_le_iff₀ hp0]; linarith) hm
  have hlist : (4:ℝ)^m*Real.exp (-10*(m:ℝ)) ≤ 1/4 := by
    rw [mul_comm (-10:ℝ), Real.exp_nat_mul, ← mul_pow, Real.exp_neg]
    apply powSmall (by positivity) _ hm
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hexp : (16:ℝ) ≤ Real.exp 10 := by
      calc
        _ ≤ (2:ℝ)^10 := by norm_num
        _ ≤ (Real.exp 1)^10 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hminor : (8:ℝ)^m/(p:ℝ)^(k*k) ≤ 1/4 := by
    rw [show m=2*(k*k) by dsimp [m]; ring, pow_mul, ← div_pow]
    apply powSmall (by positivity) _ (by positivity)
    rw [div_le_iff₀ hp0]
    linarith
  have hsing : ((p:ℝ)+1)/(p:ℝ)^2 < 1/4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((p:ℝ)-4)]
  change ((m+1:ℕ):ℝ)/(p:ℝ)^m + (4:ℝ)^m*Real.exp (-10*(m:ℝ)) +
      (8:ℝ)^m/(p:ℝ)^(k*k) + ((p:ℝ)+1)/(p:ℝ)^2 < 1
  linarith

/-- Restricting a supported radical vector to the mask gives an injection into the
radical of the principal submatrix. -/
theorem ambient_nullity_le {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
    (J : UpperPairs ι → K) (s : Finset ι) :
    Module.finrank K (CoreCompletion.radical (ChartCore.matrix J).toBilin'
      (CoreCompletion.maskSpan (Pi.basisFun K ι) s)) ≤
      Module.finrank K (PrincipalMinor.restrictedRad J s) := by
  classical
  let R := CoreCompletion.radical (ChartCore.matrix J).toBilin' (CoreCompletion.maskSpan (Pi.basisFun K ι) s)
  let restrict (x : R) : s → K := fun i => x.val i.val
  have off (x : R) (i : ι) (hi : i ∉ s) : x.val i=0 :=
    Pi.mem_spanSubset_iff.mp x.property.1 i hi
  have mem (x : R) : restrict x ∈ PrincipalMinor.restrictedRad J s := by
    apply LinearMap.mem_ker.mpr
    apply (Pi.basisFun K s).ext
    intro j
    have hj := x.property.2 ((Pi.basisFun K ι) j.val) (Submodule.subset_span ⟨j.val,j.property,rfl⟩)
    have hh : ∑ i : ι, x.val i * ChartCore.matrix J i j.val = 0 := by
      simpa [Matrix.toBilin'_apply,Pi.basisFun_apply,Pi.single_apply,mul_ite] using hj
    have hs : (∑ i : s, x.val i.val * ChartCore.matrix J i.val j.val) =
        ∑ i : ι, x.val i * ChartCore.matrix J i j.val := by
      rw [Finset.sum_coe_sort s (f:=fun i => x.val i * ChartCore.matrix J i j.val)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [off x i hi]
    simpa [Matrix.toBilin'_apply,Pi.basisFun_apply,Pi.single_apply,mul_ite,restrict] using hs.trans hh
  let f : R →ₗ[K] PrincipalMinor.restrictedRad J s :=
    { toFun := fun x => ⟨restrict x,mem x⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply LinearMap.finrank_le_finrank_of_injective (f:=f)
  intro x y h
  apply Subtype.ext
  funext i
  by_cases hi : i∈s
  · exact congrFun (congrArg Subtype.val h) ⟨i,hi⟩
  · rw [off x i hi,off y i hi]

/-- Uniform minor bounds on one form give actual nonsingular completed
coordinate cores at the claimed additive cost. -/
theorem completed_cores {K ι : Type*} [Field K] [Fintype ι] [LinearOrder ι]
    (J : UpperPairs ι → K) (h₂ : (2:K) ≠ 0)
    (hn : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥) {k : ℕ}
    (hnull : ∀ s, Module.finrank K (PrincipalMinor.restrictedRad J s) < 2*k) (s : Finset ι) :
    ∃ t : Finset ι, s ⊆ t ∧ CoreCompletion.radical (ChartCore.matrix J).toBilin'
      (CoreCompletion.maskSpan (Pi.basisFun K ι) t) = ⊥ ∧ t.card < s.card+2*k := by
  have hleft : (ChartCore.matrix J).toBilin'.SeparatingLeft := by
    intro x hx
    exact LinearMap.ker_eq_bot'.mp hn x (LinearMap.ext hx)
  obtain ⟨t,hsub,ht,hsize⟩ := CoreCompletion.completeMask (Pi.basisFun K ι) _
    (ChartCore.matrix_isAlt J h₂).isRefl hleft s
  exact ⟨t,hsub,ht, hsize.trans_lt (Nat.add_lt_add_left ((ambient_nullity_le J s).trans_lt (hnull s)) _)⟩

set_option maxHeartbeats 400000 in
/-- A single alternating form is nonsingular, controls the radial moment on
all tensor powers, has small nullity on every principal restriction, and
has list recovery on every regular assignment of the chosen Schur scheme. -/
theorem exists_form (p k ℓ t : ℕ) [Fact p.Prime] (hk : 0 < k)
    (h₂ : (2 : ZMod p) ≠ 0)
    (scheme : (Fin (2*k^2) → Fin 4) → ListRecovery.Assignment (ZMod p) (2*k^2))
    (regular : Finset (Fin (2*k^2) → Fin 4)) (hl : 0 < ℓ)
    (hL : 2000 ≤ Real.log (p:ℝ))
    (hlen : Real.log (ℓ:ℝ) ≤ (7/8:ℝ)*Real.log (p:ℝ)+Real.log 2)
    (ht : 300*(p:ℝ) ≤ (t:ℝ)*Real.log (p:ℝ))
    (hsizes : ∀ a ∈ regular, (48:ℝ)/100*(2*k^2:ℕ) ≤ (scheme a).queries ∧
       ((scheme a).added:ℝ)*Real.log (p:ℝ) ≤ (78:ℝ)/10*(2*k^2:ℕ) ∧
       (9:ℝ)/100*(scheme a).queries ≤ (scheme a).threshold ∧ (scheme a).threshold ≤ (scheme a).queries) :
    ∃ J : UpperPairs (Fin (2*k^2)) → ZMod p,
      J ∉ UniformRadial.badForms p k ∧ LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ ∧
      (∀ s : Finset (Fin (2*k^2)), Module.finrank (ZMod p) (PrincipalMinor.restrictedRad J s) < 2*k) ∧
      ∀ a ∈ regular, J ∉ ListRecovery.badOn (scheme a).row (scheme a).col
        (scheme a).disjoint (scheme a).correction (scheme a).threshold ℓ t := by
  classical
  let m := 2*k^2
  let F := UpperPairs (Fin m) → ZMod p
  let C : ℝ := Fintype.card F
  have hC : 0 < C := by dsimp [C]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hrad := UniformRadial.bad_fraction_le p k hk
  obtain ⟨S,hS,hSp⟩ := ListRecovery.simultaneous_schur scheme regular hl
    (by simpa using hL) (by simpa using hlen) (by simpa using ht) (by simpa using hsizes)
  obtain ⟨T,hT,hTp⟩ := PrincipalMinor.simultaneous_nullity (ι:= Fin m) k h₂
  have hs := ChartCore.singular_fraction hm (show Even m from ⟨k^2,by dsimp [m]; omega⟩) h₂
  let U := UniformRadial.badForms p k ∪ Sᶜ ∪ Tᶜ ∪ ChartCore.singular (ZMod p) m
  have mass (A B : Finset F) : ((A∪B).card:ℝ)/C ≤ (A.card:ℝ)/C + (B.card:ℝ)/C := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le A B) hC.le
  have hbad : ((U.card:ℝ)/C) < 1 := by
    have h₁ := mass (UniformRadial.badForms p k) Sᶜ
    have h₂' := mass (UniformRadial.badForms p k ∪ Sᶜ) Tᶜ
    have h₃ := mass (UniformRadial.badForms p k ∪ Sᶜ ∪ Tᶜ) (ChartCore.singular (ZMod p) m)
    have hp : 512 ≤ p := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (Fact.out : Nat.Prime p).pos)
      exact_mod_cast (show (512:ℝ) ≤ p by linarith)
    have all := mass_lt_one p k hp hk
    simp only [Fintype.card_fin, ZMod.card] at hS hT hs
    change (U.card:ℝ)/C ≤ _ at h₃
    change ((UniformRadial.badForms p k).card:ℝ)/C ≤ ((m+1:ℕ):ℝ)/(p:ℝ)^m at hrad
    change (Sᶜ.card:ℝ)/C ≤ (4:ℝ)^m*Real.exp (-10*(m:ℝ)) at hS
    have hT' : (Tᶜ.card:ℝ)/C ≤ (8:ℝ)^m/(p:ℝ)^(k*k) := by
      simpa only [Finset.card_compl] using hT
    change ((ChartCore.singular (ZMod p) m).card:ℝ)/C ≤ ((p:ℝ)+1)/(p:ℝ)^2 at hs
    change ((m+1:ℕ):ℝ)/(p:ℝ)^m + (4:ℝ)^m*Real.exp (-10*(m:ℝ)) +
      (8:ℝ)^m/(p:ℝ)^(k*k) + ((p:ℝ)+1)/(p:ℝ)^2 < 1 at all
    linarith only [h₁,h₂',h₃,hrad,hS,hT',hs,all]
  have hne : U ≠ univ := by
    intro he
    rw [he,card_univ] at hbad
    change C/C < 1 at hbad
    rw [div_self hC.ne'] at hbad
    exact (lt_irrefl _) hbad
  obtain ⟨J,hJ⟩ : ∃ J, J ∉ U := by simpa [Finset.eq_univ_iff_forall] using hne
  simp only [U,mem_union,mem_compl,not_or,not_not] at hJ
  obtain ⟨⟨⟨hr,hl'⟩,hn⟩,hd⟩ := hJ
  refine ⟨J,hr,?_,hTp J hn,hSp J hl'⟩
  simpa [ChartCore.singular] using hd

/-- The concrete Schur rectangles and supplement thresholds fix every choice
except the draw of the form. The recovered form satisfies the four events
simultaneously. -/
theorem exists_schur_form (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (hL : 2000 ≤ Real.log (p:ℝ)) :
    let m := 2*k^2
    let ℓ := ⌈(p:ℝ)^((7:ℝ)/8)⌉₊
    let t := ⌈300*(p:ℝ)/Real.log (p:ℝ)⌉₊
    ∃ J : UpperPairs (Fin m) → ZMod p,
      J ∉ UniformRadial.badForms p k ∧ LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ ∧
      (∀ s : Finset (Fin m), Module.finrank (ZMod p) (PrincipalMinor.restrictedRad J s) < 2*k) ∧
      ∀ a ∈ SchurRectangle.regular p m, let X := SchurRectangle.scheme (ZMod p) a
        J ∉ ListRecovery.badOn X.row X.col X.disjoint X.correction X.threshold ℓ t := by
  let P := (p:ℝ)
  let u := P^((7:ℝ)/8)
  have hp : 0 < P := by dsimp [P]; exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hp1 : 1 ≤ P := by dsimp [P]; exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have h₂ : (2:ZMod p) ≠ 0 := by
    have hb := Real.log_le_sub_one_of_pos hp
    have hn : 2 < p := by exact_mod_cast (show (2:ℝ) < p by dsimp [P] at hb; linarith)
    have he := CharP.cast_eq_zero_iff (ZMod p) p 2
    exact fun e => (Nat.not_dvd_of_pos_of_lt (by decide) hn) (he.mp (by simpa using e))
  have hu : 1 ≤ u := Real.one_le_rpow hp1 (by norm_num)
  have hl := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hu)
  have hlen : Real.log (⌈u⌉₊:ℝ) ≤ (7/8:ℝ)*Real.log P + Real.log 2 := by
    calc
      _ ≤ Real.log (2*u) := Real.log_le_log (by exact_mod_cast hl) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ u by linarith)])
      _ = _ := by rw [Real.log_mul (by norm_num) (by linarith : u≠0)]; dsimp [u]; rw [Real.log_rpow hp]; ring
  have ht := (div_le_iff₀ (show 0 < Real.log P by change 2000 ≤ Real.log P at hL; linarith)).mp
    (Nat.le_ceil (300*P/Real.log P))
  exact exists_form p k _ _ hk h₂ (SchurRectangle.scheme (ZMod p)) (SchurRectangle.regular p _)
    hl hL hlen ht (SchurRectangle.regular_sizes (ZMod p))

/-- One form, one physical Weyl family, and all nonsingular mask
completions at the same finite channel size. -/
theorem exists_physical_form (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (hL : 2000 ≤ Real.log (p:ℝ)) :
    let m := 2*k^2
    let ℓ := ⌈(p:ℝ)^((7:ℝ)/8)⌉₊
    let t := ⌈300*(p:ℝ)/Real.log (p:ℝ)⌉₊
    ∃ J : UpperPairs (Fin m) → ZMod p, J ∉ UniformRadial.badForms p k ∧
      LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ ∧
      (∀ s : Finset (Fin m), ∃ u : Finset (Fin m), s ⊆ u ∧
        CoreCompletion.radical (ChartCore.matrix J).toBilin'
          (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) u) = ⊥ ∧ u.card < s.card+2*k) ∧
      (∀ a ∈ SchurRectangle.regular p m, let X := SchurRectangle.scheme (ZMod p) a
        J ∉ ListRecovery.badOn X.row X.col X.disjoint X.correction X.threshold ℓ t) ∧
      ∃ R : Submodule (ZMod p) (Fin m → ZMod p), Fintype.card R = p^(m/2) ∧
        ∃ W : (Fin m → ZMod p) → Matrix R R ℂ, W 0 = 1 ∧
          (∀ v w, W v * W w = ZMod.stdAddChar (RandomForm.alternating J v w/2) • W (v+w)) ∧
          (∀ v, W (-v)=(W v)ᴴ) ∧ (∀ v, (W v).trace = if v=0 then (Fintype.card R:ℂ) else 0) := by
  obtain ⟨J,hr,hn,hnull,hl⟩ := exists_schur_form p k hk hL
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hb := Real.log_le_sub_one_of_pos hp
  have h₂ : (2:ZMod p) ≠ 0 := by
    have hn' : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
    have he := CharP.cast_eq_zero_iff (ZMod p) p 2
    exact fun e => (Nat.not_dvd_of_pos_of_lt (by decide) hn') (he.mp (by simpa using e))
  exact ⟨J,hr,hn,completed_cores J h₂ hn hnull,hl,PhysicalWeyl.exists_for_form J h₂ hn⟩

/-- An explicit fixed physical chart, with its radial inequality for every
blocklength and entangled input, completed nonsingular cores for every mask,
and simultaneous list recovery on the genuine Schur complements. -/
theorem fixed_chart (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (hL : 2000 ≤ Real.log (p:ℝ)) :
    let m := 2*k^2
    let ℓ := ⌈(p:ℝ)^((7:ℝ)/8)⌉₊
    let t := ⌈300*(p:ℝ)/Real.log (p:ℝ)⌉₊
    ∃ (J : UpperPairs (Fin m) → ZMod p) (R : Submodule (ZMod p) (Fin m → ZMod p))
      (W : (Fin m → ZMod p) → Matrix R R ℂ),
      LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ ∧ Fintype.card R = p^(m/2) ∧ W 0=1 ∧
      (∀ v w, W v*W w = ZMod.stdAddChar (RandomForm.alternating J v w/2) • W (v+w)) ∧
      (∀ v, W (-v)=(W v)ᴴ) ∧ (∀ v, (W v).trace=if v=0 then (Fintype.card R:ℂ) else 0) ∧
      (∀ s : Finset (Fin m), ∃ u : Finset (Fin m), s ⊆ u ∧
        CoreCompletion.radical (ChartCore.matrix J).toBilin'
          (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) u) = ⊥ ∧ u.card < s.card+2*k) ∧
      (∀ a ∈ SchurRectangle.regular p m, let X := SchurRectangle.scheme (ZMod p) a
        J ∉ ListRecovery.badOn X.row X.col X.disjoint X.correction X.threshold ℓ t) ∧
      ∀ (n : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 → ∀ ρ : Matrix (Fin n → R) (Fin n → R) ℂ,
        ρ.PosSemidef → ρ.trace=1 →
        (∑ v : Fin n → Fin m → ZMod p,
          (∏ j, z^(univ.filter (fun i => v j i ≠ 0)).card) *
            Complex.normSq (ρ * Moment.blockTensor (fun j => W (v j))).trace) ≤
          Real.exp (UniformRadial.slack p k * (2*k^2*n : ℕ)) * (1 + ((p:ℝ)-1)*z^2)^(k^2*n) := by
  obtain ⟨J,hr,hn,core,lists,R,hd,W,hz,hm,ha,ht⟩ := exists_physical_form p k hk hL
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hb := Real.log_le_sub_one_of_pos hp
  have h₂ : (2:ZMod p) ≠ 0 := by
    have hn' : 2<p := by exact_mod_cast (show (2:ℝ) < p by linarith)
    have he := CharP.cast_eq_zero_iff (ZMod p) p 2
    exact fun e => (Nat.not_dvd_of_pos_of_lt (by decide) hn') (he.mp (by simpa using e))
  exact ⟨J,R,W,hn,hd,hz,hm,ha,ht,core,lists,
    UniformRadial.all_blocklengths hk J hr W h₂ hz hm ha ht⟩

end Nonadditivity.CommonForm
