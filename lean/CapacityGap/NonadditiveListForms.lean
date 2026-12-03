import CapacityGap.NonadditiveListRecovery
import CapacityGap.ColorGeometry

/-! The manuscript list event for the Schur complements of one fixed alternating form. -/

noncomputable section
namespace Nonadditivity.NonadditiveList

open Finset SchurRectangle RandomForm
open scoped Classical Matrix

variable {p m : ℕ} [Fact p.Prime]

private abbrev coordinates (T : Finset (Fin m)) : Fin T.card ↪ Fin m :=
  (T.orderEmbOfFin rfl).toEmbedding

/-- The residual query matrix for disjoint sets of queried, added and core coordinates. -/
def residual (J : UpperPairs (Fin m) → ZMod p) (Q A T : Finset (Fin m)) :
    Matrix (Fin Q.card) (Fin A.card) (ZMod p) :=
  schur (coordinates Q) (coordinates A) (coordinates T) J

/-- The determinant of the principal minor selected by a core. -/
def coreDet (J : UpperPairs (Fin m) → ZMod p) (T : Finset (Fin m)) : ZMod p :=
  ((ChartCore.matrix J).submatrix (coordinates T) (coordinates T)).det

/-- Apply list recovery to a specified minor with its natural coordinate order. -/
def RecoversOn (J : UpperPairs (Fin m) → ZMod p) (Q A T : Finset (Fin m)) (B : ℕ) : Prop :=
  Recovers (fun i x => ((residual J Q A T).toLin' x) i) p B

/-- The four colors encode the core, added coordinates, queried coordinates and unused
coordinates. Only nonsingular cores are tested. The dimensions are exactly the manuscript
range, with the added-coordinate bound multiplied through by `log p`. -/
def OnForm (J : UpperPairs (Fin m) → ZMod p) (B : ℕ) : Prop :=
  ∀ a : Fin m → Fin 4,
    (m : ℝ) / 4 ≤ (positions a 2).card →
    ((positions a 1).card : ℝ) * Real.log p ≤ 200 * m →
    IsUnit (coreDet J (positions a 0)) →
    RecoversOn J (positions a 2) (positions a 1) (positions a 0) B

private def forgetCore (a : Fin m → Fin 4) (i : Fin m) : Fin 4 :=
  if a i = 0 then 3 else a i

private theorem forget_positions (a : Fin m → Fin 4) (c : Fin 4) (h0 : c ≠ 0) (h3 : c ≠ 3) :
    positions (forgetCore a) c = positions a c := by
  ext i
  by_cases h : a i = 0 <;> simp [positions, forgetCore, h, Ne.symm h0, Ne.symm h3]

private theorem forget_empty (a : Fin m → Fin 4) : positions (forgetCore a) 0 = ∅ := by
  ext i
  by_cases h : a i = 0 <;> simp [positions, forgetCore, h]

private theorem empty_core (J : UpperPairs (Fin m) → ZMod p) : IsUnit (coreDet J ∅) := by
  letI : IsEmpty (Fin (∅ : Finset (Fin m)).card) := inferInstanceAs (IsEmpty (Fin 0))
  simp [coreDet]

private theorem residual_empty (J : UpperPairs (Fin m) → ZMod p) (Q A : Finset (Fin m)) :
    residual J Q A ∅ = (ChartCore.matrix J).submatrix (coordinates Q) (coordinates A) := by
  letI : IsEmpty (Fin (∅ : Finset (Fin m)).card) := inferInstanceAs (IsEmpty (Fin 0))
  rw [residual, schur, sub_eq_self]
  ext i j
  rw [Matrix.mul_apply]
  exact Finset.sum_of_isEmpty _

/-- Lean's total matrix inverse gives zero on a singular core. In this case the
formal Schur rectangle equals the rectangle with empty core, which is among the
nonsingular cores tested on the same form. -/
theorem all_cores {J : UpperPairs (Fin m) → ZMod p} {B : ℕ} (h : OnForm J B)
    (a : Fin m → Fin 4) (hq : (m : ℝ) / 4 ≤ (positions a 2).card)
    (hb : ((positions a 1).card : ℝ) * Real.log p ≤ 200 * m) :
    Recovers (fun i x => ((residual J (positions a 2) (positions a 1)
      (positions a 0)).toLin' x) i) p B := by
  by_cases nonsingular : IsUnit (coreDet J (positions a 0))
  · exact h a hq hb nonsingular
  have q := forget_positions a 2 (by decide) (by decide)
  have b := forget_positions a 1 (by decide) (by decide)
  have e := forget_empty a
  have bare := h (forgetCore a) (q ▸ hq) (b ▸ hb) (e ▸ empty_core J)
  have same : residual J (positions a 2) (positions a 1) (positions a 0) =
      residual J (positions a 2) (positions a 1) ∅ := by
    rw [residual_empty]
    rw [residual, schur, Matrix.nonsing_inv_apply_not_isUnit _ nonsingular, Matrix.mul_zero,
      Matrix.zero_mul, sub_zero]
  rw [q, b, e] at bare
  rw [same]
  exact bare

/-- The rank cutoff and thus the word cutoff are independent of the dimension and
the number of uses. -/
def rankCutoff (p : ℕ) : ℕ := ⌈300 * (p : ℝ) / Real.log p⌉₊

def wordCutoff (p : ℕ) : ℕ := p ^ rankCutoff p

private theorem regular_count {J : UpperPairs (Fin m) → ZMod p} {B : ℕ} (h : OnForm J B)
    (a : Fin m → Fin 4) (ha : a ∈ regular p m)
    (D : Fin (positions a 2).card → Finset (ZMod p))
    (hD : ∀ i, (D i).card ≤ ⌈(p : ℝ)^((7 : ℝ)/8)⌉₊) :
    (univ.filter fun x : Fin (positions a 1).card → ZMod p =>
      (7 : ℝ)/100 * (positions a 2).card ≤ ((univ.filter fun i =>
        (residual J (positions a 2) (positions a 1) (positions a 0)).toLin' x i ∈ D i).card : ℝ)).card ≤ B := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have W : ⌈(p : ℝ) ^ ((7 : ℝ)/8)⌉₊ ≤ ⌈(p : ℝ) ^ ((9 : ℝ)/10)⌉₊ :=
    Nat.ceil_le_ceil (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
  obtain ⟨hq, hb⟩ := (mem_filter.mp ha).2
  have rows : (m : ℝ) / 4 ≤ (positions a 2).card := by linarith only [hq, Nat.cast_nonneg (α := ℝ) m]
  have added : ((positions a 1).card : ℝ) * Real.log p ≤ 200 * m := by
    linarith only [hb, Nat.cast_nonneg (α := ℝ) m]
  have recov := all_cores h a rows added
  exact recov D fun i => (hD i).trans W

/-- The list bound needed by a recovery frame holds on each regular coloring for
the original fixed word cutoff. -/
theorem frame_lists {J : UpperPairs (Fin m) → ZMod p} {B : ℕ} (h : OnForm J B)
    (a : Fin m → Fin 4) (ha : a ∈ regular p m)
    (D : Fin (positions a 2).card → Finset (ZMod p))
    (hD : ∀ i, (D i).card ≤ ⌈(p : ℝ)^((7 : ℝ)/8)⌉₊) :
    (univ.filter fun x : Fin (positions a 1).card → ZMod p =>
      (schur (ColorGeometry.coords a 2) (ColorGeometry.coords a 1) (ColorGeometry.coords a 0) J).toLin'
        x ∈ ListRecovery.agreeing D (scheme (ZMod p) a).threshold).card ≤ B := by
  classical
  have hh := regular_count h a ha D hD
  apply (Finset.card_le_card ?_).trans hh
  intro x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have hit := (mem_filter.mp (mem_filter.mp hx).2).2
  have count := Nat.ceil_le.mp hit
  convert! ((by linarith only [Nat.cast_nonneg (α := ℝ) (positions a 2).card] :
    (7 : ℝ)/100 * (positions a 2).card ≤ (9 : ℝ)/100 * (positions a 2).card).trans count) using 1

/-- The manuscript property with its explicit word cutoff supplies exactly the
list field of the previously checked chart proof, on the original form. -/
theorem chart_lists {J : UpperPairs (Fin m) → ZMod p} (h : OnForm J (wordCutoff p))
    (a : Fin m → Fin 4) (ha : a ∈ regular p m) :
    let X := scheme (ZMod p) a
    J ∉ ListRecovery.badOn X.row X.col X.disjoint X.correction X.threshold
      ⌈(p : ℝ) ^ ((7 : ℝ) / 8)⌉₊ (rankCutoff p) := by
  classical
  dsimp only
  intro bad
  obtain ⟨D, hD, hc⟩ := (mem_filter.mp bad).2
  have hh := regular_count h a ha D hD
  let X := scheme (ZMod p) a
  have rect : ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J =
      residual J (positions a 2) (positions a 1) (positions a 0) := scheme_correct a J
  rw [ZMod.card, rect] at hc
  apply (not_lt_of_ge ((Finset.card_le_card ?_).trans hh)) hc
  intro x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  simp only [mem_filter, mem_univ, true_and, ListRecovery.agreeing] at hx
  have hit := (mem_filter.mp hx).2
  have count := Nat.ceil_le.mp hit
  convert! (by linarith only [Nat.cast_nonneg (α := ℝ) (positions a 2).card] :
    (7 : ℝ)/100 * (positions a 2).card ≤ (9 : ℝ)/100 * (positions a 2).card).trans count using 1
  congr 2
  ext i
  simp
  exact ⟨fun hi => mem_filter.mpr ⟨mem_univ _, hi⟩, fun hi => (mem_filter.mp hi).2⟩

end Nonadditivity.NonadditiveList
