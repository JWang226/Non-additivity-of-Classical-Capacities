import CapacityGap.BellReadout
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The lower tail of the number of retained coordinates under the actual
Bernoulli mask weights, in finite-sum form for the decoding bound. -/
noncomputable section
namespace Nonadditivity.OneShot
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal NNReal

def retained {m : ℕ} (b : Fin m → Bool) : ℕ := (univ.filter (fun i => b i)).card

private theorem bernoulli_mgf {l : ℝ} (lo : 0 ≤ l) (hi : l ≤ 1) (t : ℝ) :
    (∑ b : Bool, (if b then l else 1-l) * Real.exp (t * (l - if b then 1 else 0))) ≤
      Real.exp (t^2/8) := by
  let q : ℝ≥0 := ⟨l,lo⟩
  have hq : q ≤ 1 := hi
  let μ := (PMF.bernoulli q hq).toMeasure
  let X (b : Bool) : ℝ := l - if b then 1 else 0
  have integral (f : Bool → ℝ) : ∫ b, f b ∂μ = (1-l)*f false + l*f true := by
    rw [PMF.integral_eq_sum]
    simp [q, NNReal.coe_sub hq, add_comm]
    rfl
  have mean : ∫ b, X b ∂μ = 0 := by rw [integral]; simp [X]; ring
  have bounds : ∀ᵐ b ∂μ, X b ∈ Set.Icc (l-1) l := ae_of_all _ (by intro b; cases b <;> simp [X])
  have subG := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (X := X) (measurable_of_finite X).aemeasurable bounds mean
  have mg := subG.mgf_le t
  rw [mgf, integral] at mg
  convert mg using 1
  · simp [X, add_comm]
  · congr 1
    simp
    ring

theorem mask_lower_tail {m : ℕ} {l a : ℝ} (lo : 0 ≤ l) (hi : l ≤ 1) (ha : 0 ≤ a) :
    (∑ b : Fin m → Bool, if (retained b : ℝ) < m*(l-a) then BellReadout.maskMass l b else 0) ≤
      Real.exp (-(2*(m:ℝ)*a^2)) := by
  let t := 4*a
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let weight (b : Bool) : ℝ := if b then l else 1-l
  have wpos (b : Bool) : 0 ≤ weight b := by cases b <;> simp [weight, lo, hi]
  have step (b : Fin m → Bool) :
      (if (retained b : ℝ) < m*(l-a) then BellReadout.maskMass l b else 0) ≤
        Real.exp (-(t*m*a)) *
          ∏ i, weight (b i) * Real.exp (t*(l - if b i then 1 else 0)) := by
    have mass : 0 ≤ BellReadout.maskMass l b := Finset.prod_nonneg (fun i _ => wpos (b i))
    rw [prod_mul_distrib, ← Real.exp_sum]
    change _ ≤ _ * (BellReadout.maskMass l b * _)
    have count : (∑ i, (if b i then 1 else 0 : ℝ)) = retained b := by simp [retained]
    rw [← mul_left_comm, ← Real.exp_add, ← mul_sum, sum_sub_distrib, count]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs with hb
    · apply le_mul_of_one_le_right mass
      apply Real.one_le_exp_iff.mpr
      nlinarith [mul_nonneg ht (sub_nonneg.mpr hb.le)]
    · exact mul_nonneg mass (Real.exp_pos _).le
  calc
    _ ≤ ∑ b : Fin m → Bool, _ := sum_le_sum (fun b _ => step b)
    _ = Real.exp (-(t*m*a)) * (∑ b : Bool, weight b * Real.exp (t*(l-if b then 1 else 0)))^m := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => weight b * Real.exp (t*(l-if b then 1 else 0)))]
      simp
    _ ≤ Real.exp (-(t*m*a)) * (Real.exp (t^2/8))^m := by
      gcongr
      exact bernoulli_mgf lo hi t
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [t]; ring

end Nonadditivity.OneShot
