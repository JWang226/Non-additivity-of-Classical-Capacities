import CapacityGap.NonadditiveForm

/-! Counting the nonsingular random forms that support the physical square charts. -/

noncomputable section
namespace Nonadditivity.NonadditiveForm

open Filter Topology Finset LocalChart RandomForm
open scoped Classical Matrix

abbrev Forms (p m : ℕ) := UpperPairs (Fin m) → ZMod p

/-- A given draw is the form of a chart with all the mask, list and norm estimates. -/
def represented {p g : ℕ} [Fact p.Prime] (J : Forms p (2*g^2)) : Prop :=
  ∃ A : Chart p g, A.J = J

private theorem represented_of_estimates {p g : ℕ} [Fact p.Prime] (hg : 0 < g)
    (two : (2 : ZMod p) ≠ 0) (J : Forms p (2*g^2))
    (regular : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥)
    (radial : J ∉ UniformRadial.badForms p g)
    (small : ∀ s, Module.finrank (ZMod p) (PrincipalMinor.restrictedRad J s) < 2*g)
    (lists : ∀ a ∈ SchurRectangle.regular p (2*g^2),
      let X := SchurRectangle.scheme (ZMod p) a
      J ∉ ListRecovery.badOn X.row X.col X.disjoint X.correction X.threshold
        ⌈(p:ℝ)^((7:ℝ)/8)⌉₊ ⌈300*(p:ℝ)/Real.log (p:ℝ)⌉₊) : represented J := by
  obtain ⟨R, hd, W, hz, hm, ha, ht⟩ := PhysicalWeyl.exists_for_form J two regular
  let B := (ChartCore.matrix J).toBilin'
  have hn : B.Nondegenerate :=
    (ChartCore.matrix_isAlt J two).isRefl.nondegenerate_iff_separatingLeft.mpr
      (fun x hx => LinearMap.ker_eq_bot'.mp regular x (LinearMap.ext hx))
  let X : CoreTensor.Representation B R :=
    ⟨W, hz, by simpa only [B, PhysicalWeyl.alternating_eq] using hm, ha, ht⟩
  choose C contains good cost using fun b : Fin (2*g^2) → Bool =>
    CommonForm.completed_cores J two regular small (Collision.trueSites b)
  exact ⟨⟨J, R, two, hn, X, by simpa using hd, C, contains, good, cost, lists,
    UniformRadial.all_blocklengths hg J radial W two hz hm ha ht⟩, rfl⟩

/-- Bad events measured here exclude singular forms. The singular probability
is counted separately and need not vanish at a fixed prime. -/
def exceptional (p g : ℕ) [Fact p.Prime] : Finset (Forms p (2*g^2)) :=
  univ.filter fun J => J ∉ ChartCore.singular (ZMod p) (2*g^2) ∧ ¬represented J

def error (p g : ℕ) : ℝ :=
  let m := 2*g^2
  ((m+1 : ℕ) : ℝ)/(p:ℝ)^m + (4:ℝ)^m * Real.exp (-10*(m:ℝ)) +
    (8:ℝ)^m/(p:ℝ)^(g*g)

theorem two_ne_zero {p : ℕ} [Fact p.Prime] (big : 2000 ≤ Real.log (p : ℝ)) : (2 : ZMod p) ≠ 0 := by
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
  have large : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
  exact fun eq => (Nat.not_dvd_of_pos_of_lt (by decide) large)
    ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using eq))

/-- A finite upper bound on the fraction of nonsingular draws that have
no chart supporting the existing fixed-form proof. The divisor counts all
alternating forms. -/
theorem exceptional_fraction (p g : ℕ) [Fact p.Prime] (hg : 0 < g)
    (big : 2000 ≤ Real.log (p : ℝ)) :
    ((exceptional p g).card : ℝ) / Fintype.card (Forms p (2*g^2)) ≤ error p g := by
  classical
  let m := 2*g^2
  let Form := Forms p m
  let C : ℝ := Fintype.card Form
  let u := (p:ℝ)^((7:ℝ)/8)
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hu : 1 ≤ u := Real.one_le_rpow hp1 (by norm_num)
  have hl := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hu)
  have hlen : Real.log (⌈u⌉₊:ℝ) ≤ (7/8:ℝ)*Real.log (p:ℝ) + Real.log 2 := by
    calc
      _ ≤ Real.log (2*u) := Real.log_le_log (by exact_mod_cast hl)
        (by linarith only [Nat.ceil_lt_add_one (show 0≤u by linarith), hu])
      _ = _ := by rw [Real.log_mul (by norm_num) (by linarith : u≠0)]; dsimp [u]; rw [Real.log_rpow hp]; ring
  have ht := (div_le_iff₀ (show 0 < Real.log (p:ℝ) by linarith)).mp
    (Nat.le_ceil (300*(p:ℝ)/Real.log (p:ℝ)))
  have two := two_ne_zero big
  obtain ⟨S, hS, lists⟩ := ListRecovery.simultaneous_schur (SchurRectangle.scheme (ZMod p))
    (SchurRectangle.regular p m) hl (by simpa using big) (by simpa using hlen) (by simpa using ht)
    (by simpa using SchurRectangle.regular_sizes (m:=m) (p:=p) (ZMod p))
  obtain ⟨T, hT, small⟩ := PrincipalMinor.simultaneous_nullity (ι:=Fin m) g two
  have sub : exceptional p g ⊆ UniformRadial.badForms p g ∪ Sᶜ ∪ Tᶜ := by
    intro J mem
    obtain ⟨ns, no⟩ := (mem_filter.mp mem).2
    by_contra! outside
    simp only [mem_union, mem_compl, not_or, not_not] at outside
    have reg : LinearMap.ker (ChartCore.matrix J).toBilin' = ⊥ := by
      simpa [ChartCore.singular] using ns
    exact no (represented_of_estimates hg two J reg outside.1.1 (small J outside.2) (lists J outside.1.2))
  have pos : 0 < C := by dsimp [C]; positivity
  have union_bound (A B : Finset Form) : ((A∪B).card : ℝ)/C ≤ (A.card : ℝ)/C + (B.card : ℝ)/C := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le A B) pos.le
  have radial := UniformRadial.bad_fraction_le p g hg
  have mass := div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub) : (_ : ℝ) ≤ _) pos.le
  have ab := union_bound (UniformRadial.badForms p g) Sᶜ
  have abc := union_bound (UniformRadial.badForms p g ∪ Sᶜ) Tᶜ
  simp only [Fintype.card_fin, ZMod.card] at hS hT
  change (Sᶜ.card : ℝ)/C ≤ _ at hS
  have minor : (Tᶜ.card : ℝ)/C ≤ (8:ℝ)^m/(p:ℝ)^(g*g) := by
    simpa only [card_compl] using hT
  change ((UniformRadial.badForms p g).card : ℝ)/C ≤ ((m+1:ℕ):ℝ)/(p:ℝ)^m at radial
  change ((exceptional p g).card : ℝ)/C ≤ ((m+1:ℕ):ℝ)/(p:ℝ)^m +
    (4:ℝ)^m*Real.exp (-10*(m:ℝ)) + (8:ℝ)^m/(p:ℝ)^(g*g)
  linarith only [mass, ab, abc, radial, hS, minor]

theorem error_tendsto {p : ℕ} (hp : 64 < p) : Tendsto (error p) atTop (𝓝 0) := by
  have pp : (64 : ℝ) < p := by exact_mod_cast hp
  have p1 : (1 : ℝ) < p := by linarith
  have grow : Tendsto (fun g : ℕ => g*g) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro k
    refine ⟨max 1 k, fun g hg => ?_⟩
    have one := (le_max_left 1 k).trans hg
    exact ((le_max_right 1 k).trans hg).trans (by nlinarith)
  have size : Tendsto (fun g : ℕ => 2*g^2) atTop atTop :=
    tendsto_atTop_mono (fun g => by nlinarith [Nat.zero_le (g*g)]) grow
  have first : Tendsto (fun g : ℕ => ((2*g^2+1:ℕ):ℝ)/(p:ℝ)^(2*g^2)) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 1 p1).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 p1)).comp size
    simpa [Function.comp_def, add_div] using ht
  have exp : 4 < Real.exp (10 : ℝ) := by
    have h := Real.add_one_le_exp (10 : ℝ)
    linarith
  have second := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 4 / Real.exp (10:ℝ))
    ((div_lt_one (Real.exp_pos _)).2 exp)).comp size
  have third := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 64 / (p:ℝ))
    ((div_lt_one (by linarith : (0:ℝ)<p)).2 pp)).comp grow
  have eq₂ (m : ℕ) : (4:ℝ)^m * Real.exp (-10*(m:ℝ)) = (4/Real.exp 10)^m := by
    rw [mul_comm (-10 : ℝ), Real.exp_nat_mul, Real.exp_neg, ← mul_pow, div_eq_mul_inv]
  have eq₃ (g : ℕ) : (8:ℝ)^(2*g^2)/(p:ℝ)^(g*g) = (64/(p:ℝ))^(g*g) := by
    rw [div_pow, show (2*g^2 : ℕ) = 2*(g*g) by ring, pow_mul]
    norm_num
  change Tendsto (fun g : ℕ => ((2*g^2+1 : ℕ) : ℝ)/(p:ℝ)^(2*g^2) +
    (4:ℝ)^(2*g^2)*Real.exp (-10*((2*g^2:ℕ):ℝ)) + (8:ℝ)^(2*g^2)/(p:ℝ)^(g*g)) _ _
  simpa only [eq₂, eq₃, Function.comp_apply, zero_add] using (first.add second).add third

end Nonadditivity.NonadditiveForm
