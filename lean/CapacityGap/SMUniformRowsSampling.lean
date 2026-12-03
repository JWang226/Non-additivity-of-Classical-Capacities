import CapacityGap.NonadditiveListRecovery

/-! Independent uniform queries on a finite support. A prefix contributes one
term for each answer cell, weighted by the number of surviving words. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical

variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

/-- Sum over answers and average over a fresh uniform row. Iterating this
operator samples the rows independently, including repetitions. -/
def freshRow (f : Fin q → X → Y) : Module.End ℝ (Finset X → ℝ) where
  toFun g s := (∑ i, ∑ y, g (cell s (f i) y)) / q
  map_add' u v := by ext s; simp [Finset.sum_add_distrib, add_div]
  map_smul' c u := by ext s; simp [← Finset.mul_sum]; ring

theorem freshRow_mono (f : Fin q → X → Y) {a b : Finset X → ℝ} (h : a ≤ b) :
    freshRow f a ≤ freshRow f b := by
  intro s
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => sum_le_sum fun y _ => h _

private theorem pow_mono (f : Fin q → X → Y) (j : ℕ) {a b : Finset X → ℝ}
    (h : a ≤ b) : (freshRow f ^ j) a ≤ (freshRow f ^ j) b := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [pow_succ']
    exact freshRow_mono f ih

/-- Summation of a per-word observable survives every possible prefix
partition. In particular the total mass and per-row test costs telescope. -/
theorem freshRow_sum (f : Fin q → X → Y) (hq : 0<q) (u : X → ℝ) :
    freshRow f (fun s => ∑ x ∈ s, u x) = fun s => ∑ x ∈ s, u x := by
  ext s
  change (∑ i, ∑ y, ∑ x ∈ cell s (f i) y, u x) / q = _
  simp [cell_sum, hq.ne']

private theorem pow_sum (f : Fin q → X → Y) (hq : 0<q) (u : X → ℝ) (j : ℕ) :
    (freshRow f ^ j) (fun s => ∑ x ∈ s, u x) = fun s => ∑ x ∈ s, u x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Module.End.mul_apply, freshRow_sum f hq, ih]

private theorem pow_const (f : Fin q → X → Y) (hq : 0<q) (c : ℝ) (j : ℕ) :
    (freshRow f ^ j) (fun _ => c) = fun _ => (Fintype.card Y : ℝ)^j * c := by
  induction j with
  | zero => ext; simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    ext s
    change (∑ _ : Fin q, ∑ _ : Y, (Fintype.card Y : ℝ)^j*c) / q = _
    simp [pow_succ, hq.ne']
    ring

/-- At depth j there are at most |Y|^j possible answer cells for fixed
drawn rows. A constant loss per small cell therefore costs at most that
many copies of the loss. -/
theorem independent_rows_difference (f : Fin q → X → Y) (hq : 0<q)
    (information : Finset X → ℝ)
    (cost : X → ℝ) (gain penalty : ℝ)
    (one : ∀ s, (∑ x ∈ s, (gain-cost x)) - penalty ≤
      information s - freshRow f information s)
    (s : Finset X) (ℓ : ℕ) (rate : ℝ)
    (small : ∀ j < ℓ, (Fintype.card Y : ℝ)^j * penalty ≤ (gain-rate)*s.card) :
    (ℓ : ℝ) * ((s.card : ℝ)*rate - ∑ x ∈ s, cost x) ≤ information s - (freshRow f ^ ℓ) information s := by
  have atDepth (j : ℕ) (hj : j < ℓ) :
      (s.card : ℝ)*rate - ∑ x ∈ s, cost x ≤
        (freshRow f ^ j) information s - (freshRow f ^ (j+1)) information s := by
    have h := pow_mono f j (a := (fun u => ∑ x ∈ u, (gain - cost x)) - (fun _ => penalty))
      (b := information - freshRow f information) one s
    simp only [map_sub, Pi.sub_apply, pow_sum f hq, pow_const f hq] at h
    rw [pow_succ, Module.End.mul_apply]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at h
    linarith only [h, small j hj]
  have telescope (j : ℕ) (hj : j ≤ ℓ) :
      (j : ℝ)*((s.card : ℝ)*rate - ∑ x ∈ s, cost x) ≤
        information s - (freshRow f ^ j) information s := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := ih (by omega)
      have next := atDepth j (by omega)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [h,next]
  exact telescope ℓ le_rfl

end Nonadditivity.SMUniformRows
