import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Classical part of the Bell calculation. The conditional noise is uniform
on a product of lists. The statements cover every choice of the reported lists. -/
namespace Nonadditivity.Bell

open Finset

/-- Shannon entropy in nats of a mass function on a finite alphabet. -/
noncomputable def entropy {G : Type*} [Fintype G] (q : G → ℝ) : ℝ :=
  -∑ y, q y * Real.log (q y)

noncomputable def uniformOn {G : Type*} [DecidableEq G] (S : Finset G) (y : G) : ℝ :=
  if y ∈ S then (S.card : ℝ)⁻¹ else 0

theorem uniform_sums_one {G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) : ∑ y, uniformOn S y = 1 := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  simp [uniformOn, hn]

theorem entropy_uniform {G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) : entropy (uniformOn S) = Real.log S.card := by
  classical
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  unfold entropy uniformOn
  simp only [apply_ite Real.log, ite_mul, mul_ite, mul_zero, zero_mul,
    Real.log_inv, Real.log_zero]
  simp [hn]

/-- A uniform input flattens every additive displacement law, even for a fixed flag. -/
theorem additiveUniformOutput {G : Type*} [Fintype G] [AddCommGroup G]
    (noise : G → ℝ) (hn : ∑ y, noise y = 1) (y : G) :
    (∑ x, (Fintype.card G : ℝ)⁻¹ * noise (y-x)) = (Fintype.card G : ℝ)⁻¹ := by
  rw [← Finset.mul_sum]
  have he := (Equiv.subLeft y).sum_comp noise
  change (∑ x, noise (y-x)) = ∑ x, noise x at he
  rw [he, hn, mul_one]

private def bitWeight (q : ℝ) (bit : Bool) : ℝ := if bit then q else 1-q

private theorem retainedWeight {m : ℕ} (q : ℝ) (j : Fin m) :
    (∑ b : Fin m → Bool, (∏ i, bitWeight q (b i)) *
      (if b j then (1:ℝ) else 0)) = q := by
  classical
  let g (i : Fin m) (bit : Bool) : ℝ :=
    bitWeight q bit * (if i = j then (if bit then 1 else 0) else 1)
  have form (b : Fin m → Bool) : (∏ i, g i (b i)) =
      (∏ i, bitWeight q (b i)) * (if b j then (1:ℝ) else 0) := by
    unfold g
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [← form]
  rw [← Fintype.prod_sum]
  have row (i : Fin m) : (∑ bit, g i bit) = if i = j then q else 1 := by
    rw [Fintype.sum_bool]
    by_cases hij : i = j <;> simp [g, bitWeight, hij]
  simp_rw [row]
  simp

/-- Conditional entropy deficit, averaged over Bernoulli masks, for uniform Bell labels. -/
theorem flaggedRate {m p h : ℕ} [NeZero p] (hh : 0 < h) (retention : ℝ)
    (H : Fin m → Finset (ZMod p)) (hc : ∀ i, (H i).card = h) :
    (∑ b : Fin m → Bool, (∏ i, if b i then retention else 1-retention) *
      (Real.log ((p:ℝ)^m) -
       Real.log ((Fintype.piFinset (fun i => if b i then H i else Finset.univ)).card : ℝ))) =
    (m:ℝ) * retention * Real.log ((p:ℝ)/h) := by
  classical
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  let rate := Real.log ((p:ℝ)/h)
  have point (b : Fin m → Bool) :
      Real.log ((p:ℝ)^m) -
        Real.log ((Fintype.piFinset (fun i => if b i then H i else Finset.univ)).card : ℝ) =
        ∑ i, (if b i then (1:ℝ) else 0) * rate := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    rw [Real.log_prod (fun i _ => by cases b i <;> simp [hc, hp', hh'])]
    rw [Real.log_pow]
    have Hconst : (m : ℝ) * Real.log p = ∑ _i : Fin m, Real.log p := by simp
    rw [Hconst, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases b i <;> simp [hc, rate, Real.log_div hp' hh']
  simp_rw [point, Finset.mul_sum]
  rw [Finset.sum_comm]
  have fixed (i : Fin m) :
      (∑ b : Fin m → Bool, (∏ k, if b k then retention else 1-retention) *
        ((if b i then (1:ℝ) else 0) * rate)) = retention * rate := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    exact congrArg (· * rate) (retainedWeight retention i)
  simp_rw [fixed]
  simp [rate, mul_assoc]

end Nonadditivity.Bell
