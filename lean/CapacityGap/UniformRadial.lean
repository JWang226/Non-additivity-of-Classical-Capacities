import CapacityGap.RandomMoment
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A uniform Weyl-moment event

At block size `2 k²`, an order-`2 k` trace and a grid of `2 k² + 1` points
control the radial moment simultaneously for all numbers of uses and input states.
-/

noncomputable section
namespace Nonadditivity.UniformRadial

open RandomForm RandomMoment
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator ComplexOrder

/-- Equally spaced points on the unit interval, including its endpoints. -/
def grid (m : ℕ) : Finset ℝ := (Finset.range (m+1)).image (fun j : ℕ => (j : ℝ)/m)

private theorem grid_bounds {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : w ∈ grid m) :
    0 ≤ w ∧ w ≤ 1 := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  constructor
  · positivity
  · exact (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hjm)

private theorem next_grid_point {m : ℕ} (hm : 0 < m) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ w ∈ grid m, z ≤ w ∧ (w-z)*(m : ℝ) ≤ 1 := by
  let j := ⌈z*(m : ℝ)⌉₊
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj : j ≤ m := Nat.ceil_le.mpr (by nlinarith)
  refine ⟨(j : ℝ)/m, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩, ?_, ?_⟩
  · exact (le_div_iff₀ hm').mpr (Nat.le_ceil _)
  · have hlt := Nat.ceil_lt_add_one (show 0 ≤ z*(m : ℝ) by positivity)
    rw [sub_mul, div_mul_cancel₀ _ hm'.ne']
    linarith

/-- Exceptional forms on the grid at a square block parameter. -/
def badForms (p k : ℕ) [Fact p.Prime] : Finset (UpperPairs (Fin (2*k^2)) → ZMod p) := by
  classical
  exact Finset.univ.filter (fun J => ∃ w ∈ grid (2*k^2),
    (p : ℝ)^(4*k) * (1 + ((p : ℝ)-1)*w^2)^(k^2) ≤ ‖radialOperator J w‖)

/-- Explicit exceptional fraction, with one choice of the form for all grid points. -/
theorem bad_fraction_le (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    ((badForms p k).card : ℝ) / Fintype.card (UpperPairs (Fin (2*k^2)) → ZMod p) ≤
      ((2*k^2+1 : ℕ) : ℝ) / (p : ℝ)^(2*k^2) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have h := fraction_large_regular_norm_grid (p := p) (k^2) k (grid (2*k^2))
    (fun _ h => grid_bounds (by positivity) h) ((p:ℝ)^(4*k)) (by positivity)
  refine h.trans ?_
  have card : (grid (2*k^2)).card ≤ 2*k^2+1 :=
    Finset.card_image_le.trans (Finset.card_range _).le
  have ratio : (p : ℝ)^(2*k^2 + (2*k)*(2*k)) / ((p : ℝ)^(4*k))^(2*k) = 1/(p : ℝ)^(2*k^2) := by
    rw [← pow_mul, show (4*k)*(2*k) = (2*k^2+(2*k)*(2*k)) + 2*k^2 by ring, pow_add]
    field_simp [hp.ne']
    simp only [pow_add]
    ring
  rw [ratio, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

private theorem mesh_correction {p d : ℕ} (hp : 1 ≤ p) (hd : 0 < d) {z w : ℝ}
    (hzw : z ≤ w) (hw : w ≤ 1) (hmesh : (w-z)*(2*d : ℕ) ≤ 1) :
    (1 + ((p : ℝ)-1)*w^2)^d ≤ Real.exp ((p : ℝ)-1) * (1 + ((p : ℝ)-1)*z^2)^d := by
  let q := (p : ℝ)-1
  have hq : 0 ≤ q := by dsimp [q]; exact sub_nonneg.mpr (by exact_mod_cast hp)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hw' := (mul_le_mul_of_nonneg_left (show w+z ≤ 2 by linarith) (sub_nonneg.mpr hzw))
  push_cast at hmesh
  have herr : w^2 - z^2 ≤ 1/(d : ℝ) := by
    apply (le_div_iff₀ hd').mpr
    nlinarith [mul_le_mul_of_nonneg_right hw' hd'.le]
  have hbase : 1 + q*w^2 ≤ (1+q/(d : ℝ))*(1+q*z^2) := by
    have hm := mul_le_mul_of_nonneg_left herr hq
    have hn : 0 ≤ q/(d : ℝ) * (q*z^2) := by positivity
    rw [mul_sub, mul_one_div] at hm
    nlinarith
  have hfit : 1 + q/(d : ℝ) ≤ Real.exp (q/(d : ℝ)) := by linarith [Real.add_one_le_exp (q/(d : ℝ))]
  have hfactor : (1 + q/(d : ℝ))^d ≤ Real.exp q := by
    have ht := pow_le_pow_left₀ (show 0 ≤ 1 + q/(d : ℝ) by positivity) hfit d
    rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ hd'.ne'] at ht
  exact (pow_le_pow_left₀ (show 0 ≤ 1+q*w^2 by positivity) hbase d).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hfactor (by positivity))

open Filter Topology

private theorem size_tendsto : Tendsto (fun k : ℕ => 2*k^2) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro a
  refine ⟨a, fun k hk => ?_⟩
  by_cases h : k = 0
  · simp_all
  · have hk1 : 1 ≤ k := by omega
    nlinarith [Nat.mul_le_mul_left k hk1]

/-- The exceptional fraction vanishes along the explicit even block sizes `2*k²`. -/
theorem bad_fraction_tendsto (p : ℕ) [Fact p.Prime] :
    Tendsto (fun k : ℕ => ((badForms p k).card : ℝ) /
      Fintype.card (UpperPairs (Fin (2*k^2)) → ZMod p)) atTop (𝓝 0) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hp).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 hp)).comp size_tendsto
  have hupper : Tendsto (fun k : ℕ => ((2*k^2+1 : ℕ) : ℝ) / (p : ℝ)^(2*k^2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, add_div] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall (fun k => by positivity)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact bad_fraction_le p k hk

/-- Per-coordinate cost of the grid and of the single-block prefactor. -/
def slack (p k : ℕ) : ℝ := 2 * Real.log p / k + ((p : ℝ)-1) / (2*k^2 : ℕ)

theorem slack_tendsto (p : ℕ) : Tendsto (slack p) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log p)).add
    ((tendsto_const_div_atTop_nhds_zero_nat ((p : ℝ)-1)).comp size_tendsto)
  change Tendsto (fun k : ℕ => 2 * Real.log p / k + ((p : ℝ)-1) / (2*k^2 : ℕ)) atTop (𝓝 0)
  simpa [Function.comp_def] using h

private theorem slack_factor (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    (p : ℝ)^(4*k) * Real.exp ((p : ℝ)-1) = Real.exp (slack p k * (2*k^2 : ℕ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  rw [show slack p k * (2*k^2 : ℕ) = ((4*k : ℕ) : ℝ)*Real.log p + ((p : ℝ)-1) by
    unfold slack; push_cast; field_simp; ring]
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hp']

/-- Outside a single exceptional set, the Weyl coefficient bound holds for
every radial parameter and every density matrix on every tensor power.
The exceptional set is independent of the blocklength and input state. -/
theorem all_blocklengths {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (J : UpperPairs (Fin (2*k^2)) → ZMod p) (hgood : J ∉ badForms p k)
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (W : (Fin (2*k^2) → ZMod p) → Matrix d d ℂ)
    (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
    (hmul : ∀ v w, W v * W w = ZMod.stdAddChar (alternating J v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v) = (W v)ᴴ)
    (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
    (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (ρ : Matrix (Fin n → d) (Fin n → d) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (∑ v : Fin n → Fin (2*k^2) → ZMod p,
      (∏ j, z^(Finset.univ.filter (fun i => v j i ≠ 0)).card) *
        Complex.normSq (ρ * Moment.blockTensor (fun j => W (v j))).trace) ≤
      Real.exp (slack p k * (2*k^2*n : ℕ)) * (1 + ((p : ℝ)-1)*z^2)^(k^2*n) := by
  classical
  let m := 2*k^2
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨w, hw, hzw, hmesh⟩ := next_grid_point hm z hz hz1
  have hg : ‖radialOperator J w‖ < (p : ℝ)^(4*k) * (1 + ((p : ℝ)-1)*w^2)^(k^2) := by
    by_contra! hn
    exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hn⟩)
  let weight (v : Fin m → ZMod p) := w^(Finset.univ.filter (fun i => v i ≠ 0)).card
  have hwgt (v : Fin m → ZMod p) : weight (-v) = weight v := by simp [weight]
  have hherm := Moment.doubled_isHermitian weight W hwgt hadj
  have hstate := Moment.product_moment_le weight W hherm ρ hρ htr
  simp only [weight, Complex.ofReal_pow, Fintype.card_fin] at hstate
  rw [doubled_norm_eq_regular J W h2 hzero hmul hadj htrace] at hstate
  have hmsh := mesh_correction (Fact.out : Nat.Prime p).one_le (show 0 < k^2 by positivity)
    hzw (grid_bounds hm hw).2 hmesh
  calc
    _ ≤ ∑ v : Fin n → Fin m → ZMod p,
        (∏ j, w^(Finset.univ.filter (fun i => v j i ≠ 0)).card) *
          Complex.normSq (ρ * Moment.blockTensor (fun j => W (v j))).trace := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
      apply Finset.prod_le_prod (fun i _ => pow_nonneg hz _)
      exact fun i _ => pow_le_pow_left₀ hz hzw _
    _ ≤ ‖radialOperator J w‖^n := hstate
    _ ≤ ((p:ℝ)^(4*k) * (Real.exp ((p:ℝ)-1) * (1 + ((p:ℝ)-1)*z^2)^(k^2)))^n := by
      apply pow_le_pow_left₀ (norm_nonneg _) (hg.le.trans _)
      exact mul_le_mul_of_nonneg_left hmsh (by positivity)
    _ = _ := by
      rw [← mul_assoc, slack_factor p k hk, mul_pow, ← Real.exp_nat_mul, ← pow_mul]
      push_cast
      congr 2; ring

/-- One set of alternating forms works simultaneously for all physical Weyl
realizations and for every use count, radial parameter, and entangled block input.
The complementary fraction is bounded explicitly at the fixed size `2*k²`. -/
theorem simultaneous_radial_event (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    ∃ G : Finset (UpperPairs (Fin (2*k^2)) → ZMod p),
      ((Gᶜ.card : ℝ) / Fintype.card (UpperPairs (Fin (2*k^2)) → ZMod p) ≤
        ((2*k^2+1 : ℕ) : ℝ) / (p : ℝ)^(2*k^2)) ∧
      ∀ J ∈ G, ∀ (d : Type) [Fintype d] [DecidableEq d] [Nonempty d]
        (W : (Fin (2*k^2) → ZMod p) → Matrix d d ℂ)
        (_h2 : (2 : ZMod p) ≠ 0) (_hzero : W 0 = 1)
        (_hmul : ∀ v w, W v * W w = ZMod.stdAddChar (alternating J v w / 2) • W (v+w))
        (_hadj : ∀ v, W (-v) = (W v)ᴴ)
        (_htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
        (n : ℕ) (z : ℝ) (_hz : 0 ≤ z) (_hz1 : z ≤ 1)
        (ρ : Matrix (Fin n → d) (Fin n → d) ℂ) (_hρ : ρ.PosSemidef) (_htr : ρ.trace = 1),
        (∑ v : Fin n → Fin (2*k^2) → ZMod p,
          (∏ j, z^(Finset.univ.filter (fun i => v j i ≠ 0)).card) *
            Complex.normSq (ρ * Moment.blockTensor (fun j => W (v j))).trace) ≤
          Real.exp (slack p k * (2*k^2*n : ℕ)) * (1 + ((p : ℝ)-1)*z^2)^(k^2*n) := by
  classical
  refine ⟨(badForms p k)ᶜ, ?_, ?_⟩
  · simpa using bad_fraction_le p k hk
  · intro J hJ d _ _ _ W h2 hzero hmul hadj htrace n z hz hz1 ρ hρ htr
    exact all_blocklengths hk J (Finset.mem_compl.mp hJ) W h2 hzero hmul hadj htrace n z hz hz1 ρ hρ htr

end Nonadditivity.UniformRadial
