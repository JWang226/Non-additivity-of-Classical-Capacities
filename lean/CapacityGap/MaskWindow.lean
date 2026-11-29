import CapacityGap.Collision
import CapacityGap.WindowTests
import CapacityGap.MaskAffinity
import Mathlib.Tactic

noncomputable section
namespace Nonadditivity.MaskCore
open Channels Entropy
open scoped Matrix MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
abbrev Mat (d : Type*) := Matrix d d ℂ

/-- A projective finite group average commutes with every Kraus operator,
including on states with nontrivial kernel. -/
theorem projective_twirl_commutes {G : Type*} [AddCommGroup G] [Fintype G]
    (U : G → unitary (Mat d))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * U z = c • (U (y+z) : Mat d))
    (a : DensityMatrix d) (y : G) :
    Commute ((KrausChannel.uniformUnitary U).output a).matrix
      ((KrausChannel.uniformUnitary U).kraus y) := by
  let T := KrausChannel.uniformUnitary U
  let b := T.output a
  let N : ℂ := Fintype.card G
  have heq : b.matrix = N⁻¹ • ∑ k, Collision.translate U k a.matrix := by
    change (KrausChannel.uniformUnitary U).map _ = _
    simp [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Collision.translate, N, Finset.smul_sum]
  have hs : Collision.translate U y b.matrix = b.matrix := by
    rw [heq]
    dsimp only [Collision.translate]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    change (∑ z, Collision.translate U y (Collision.translate U z a.matrix)) = _
    simp_rw [Collision.translate_add U hmul]
    exact Equiv.sum_comp (Equiv.addLeft y) (fun z => Collision.translate U z a.matrix)
  have hU : (U y : Mat d)ᴴ * U y = 1 := Unitary.coe_star_mul_self _
  have comm : Commute b.matrix (U y : Mat d) := by
    have h := congrArg (fun X : Mat d => X*(U y : Mat d)) hs
    dsimp only [Collision.translate] at h
    rw [Matrix.mul_assoc _ (U y : Mat d)ᴴ, hU, Matrix.mul_one] at h
    exact h.symm
  change Commute b.matrix ((Real.sqrt (1/Fintype.card G:ℝ):ℂ) • (U y : Mat d))
  exact comm.smul_right _

/-- The core Kraus commutation used in logarithmic-window packing holds
for every actual mask of a projective Weyl family. -/
theorem mask_core_commutes {p m : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * U z = c • (U (y+z) : Mat d))
    (b : Fin m → Bool) (a : DensityMatrix d) (y : Fin m → ZMod p) :
    Commute ((MaskAction.conditionalChannel b U).output a).matrix
      ((MaskAction.conditionalChannel b U).kraus y) := by
  apply projective_twirl_commutes
  intro x z
  have h : MaskAction.erase b (x+z) = MaskAction.erase b x + MaskAction.erase b z := by
    funext j
    cases h : b j <;> simp [MaskAction.erase, h]
  rw [h]
  exact hmul _ _

/-- The matched-window extraction with the full physical core Kraus channel.
Its input may be the retained-coordinate state at any blocklength. -/
theorem mask_window_test {L : Type*} [Fintype L] [DecidableEq L] {p m : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Mat d))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Mat d) * U z = c • (U (y+z) : Mat d))
    (mask : Fin m → Bool) (a : DensityMatrix d) (τ υ : ℝ → Option L)
    (z : L → ℝ) (K ω : ℝ) (hK : 0 < K) (hz : ∀ l, 0 < z l)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0)
    (hlower : ∀ l i, τ (a.weights i) = some l → K*z l ≤ a.weights i)
    (hupper : ∀ l j, υ (((MaskAction.conditionalChannel mask U).output a).weights j) = some l →
      ((MaskAction.conditionalChannel mask U).output a).weights j ≤ Real.exp ω*z l) :
    let T := MaskAction.conditionalChannel mask U
    let b := T.output a
    let P := Affinity.binnedEffect a b τ υ
    0 ≤ P ∧ P ≤ 1 ∧ 1-2*(1-Affinity.agreedMass a b τ υ) ≤ (a.matrix*P).trace.re ∧
      T.map P ≤ (K⁻¹ * Real.exp ω) • (1 : Mat d) :=
  Affinity.binned_local_test _ a τ υ z K ω hK hz hc (mask_core_commutes U hmul mask a) hlower hupper

/-- The local affinity inequality for two actual adjacent masked outputs,
with all support conditions supplied by the conditional Kraus sum. -/
theorem mask_affinity {p m : ℕ} [NeZero p] (U : (Fin m → ZMod p) → unitary (Mat d))
    (mask : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) (P : Mat d)
    (hP : 0 ≤ P) (hP1 : P ≤ 1) :
    let a := (MaskAction.conditionalChannel (Function.update mask i true) U).output ρ
    let b := (MaskAction.conditionalChannel mask U).output ρ
    Real.exp (-Affinity.relativeEntropy a b) - 4*Real.sqrt (1-(a.matrix*P).trace.re) ≤
      (P*CFC.sqrt b.matrix*P*CFC.sqrt b.matrix).trace.re :=
  Affinity.effect_affinity _ _ P (MaskAffinity.adjacent_domination U mask i ρ) hP hP1

/-- The same grid offset serves all summands in an arbitrary finite weighted
family of pairs. Positions x,y are in units of one micro-bin. Each large
bin contains q micro-bins. Dimension and the number of pairs do not enter
the disagreement bound. -/
theorem exists_common_offset {A : Type*} [Fintype A] (q : ℕ) (hq : 0 < q)
    (μ x y : A → ℝ) (hμ : ∀ k, 0 ≤ μ k) (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) :
    ∃ t ∈ Finset.range q,
      (∑ k, μ k * (if (⌊x k⌋₊+t)/q = (⌊y k⌋₊+t)/q then 0 else 1)) ≤
        (∑ k, μ k * (1+|x k-y k|)) / q := by
  let g (k : A) (t : ℕ) : ℝ :=
    if (⌊x k⌋₊+t)/q = (⌊y k⌋₊+t)/q then 0 else 1
  have bound (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ⌊u⌋₊ ≤ ⌊v⌋₊) :
      (∑ t ∈ Finset.range q, (if (⌊u⌋₊+t)/q = (⌊v⌋₊+t)/q then 0 else 1 : ℝ)) ≤ 1+|u-v| := by
    have hc := Collision.count_cuts hq h
    have hb : (∑ t ∈ Finset.range q, (if (⌊u⌋₊+t)/q = (⌊v⌋₊+t)/q then 0 else 1 : ℝ)) ≤
        (⌊v⌋₊:ℝ) - (⌊u⌋₊:ℝ) := by
      rw [← Nat.cast_sub h]
      exact_mod_cast hc
    exact hb.trans (by linarith only [Nat.floor_le hv, Nat.lt_floor_add_one u, neg_le_abs (u-v)])
  have each (k : A) : (∑ t ∈ Finset.range q, g k t) ≤ 1+|x k-y k| := by
    rcases le_total ⌊x k⌋₊ ⌊y k⌋₊ with h | h
    · exact bound _ _ (hx k) (hy k) h
    · simpa only [g, eq_comm, abs_sub_comm (y k) (x k)] using bound _ _ (hy k) (hx k) h
  have hs : (∑ t ∈ Finset.range q, ∑ k, μ k * g k t) ≤ ∑ k, μ k * (1+|x k-y k|) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro k _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (each k) (hμ k)
  by_contra! hn
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hq.ne')
    (fun t ht => hn t ht)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')] at hlt
  exact (not_lt_of_ge hs) hlt

end Nonadditivity.MaskCore
