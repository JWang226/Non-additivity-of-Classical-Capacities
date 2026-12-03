import Mathlib.Analysis.SpecialFunctions.Log.Base
import CapacityGap.SMMixtureRows
import CapacityGap.SMUniformRows

open Finset Nonadditivity Nonadditivity.Entropy
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- SM, information from independent row queries. The alphabet contains all
words of length b. The tests are applied to the word's conditional state and
the entropy on the right is the Holevo information in nats. -/
theorem Nonadditivity.SMRows.word_information_sharp
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 10^8 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : ∀ D : Fin q → Finset (ZMod p),
      (∀ i, (D i).card ≤ ⌈(p : ℝ)^((9 : ℝ)/10)⌉₊) →
      (univ.filter fun x : Fin b → ZMod p =>
        (7 : ℝ)/100*q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ)).card ≤ B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.log H ≤ Real.log p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (32 : ℝ)/100 * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (B : ℝ) - Real.log p) -
        ((b : ℝ)*Real.log p/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  refine SMRows.lift_word_uniform_bound w hw hs ρ
    (fun i x => 1-((ρ x).matrix * E i (f i x)).trace.re) (fun S hS => ?_)
  have recovered : NonadditiveList.Recovers f p B := lists
  have alphabet : Fintype.card (ZMod p) = p := ZMod.card p
  have words : Fintype.card (Fin b → ZMod p) ≤ p^b := by simp [ZMod.card]
  exact SMUniformRows.uniform_support_information hp hq hB large alphabet words f recovered
    ρ E pos contractive H hH small packing S hS

theorem Nonadditivity.SMRows.word_information
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 10^8 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : ∀ D : Fin q → Finset (ZMod p),
      (∀ i, (D i).card ≤ ⌈(p : ℝ)^((9 : ℝ)/10)⌉₊) →
      (univ.filter fun x : Fin b → ZMod p =>
        (7 : ℝ)/100*q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ)).card ≤ B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.log H ≤ Real.log p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (32 : ℝ)/100 * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (100*(B : ℝ)) - Real.log p) -
        ((b : ℝ)*Real.log p/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  have sharp := word_information_sharp hp large hq hB f lists w hw hs ρ E pos contractive H hH small packing
  have loss := Real.log_le_log (Nat.cast_pos.mpr hB : (0:ℝ) < B)
    (show (B:ℝ) ≤ 100 * B by linarith [Nat.cast_nonneg (α := ℝ) B])
  linarith only [sharp, loss]

/-- The row-query inequality with the finite overhead stated in the manuscript. -/
theorem Nonadditivity.SMRows.word_information_bits
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 10^8 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : ∀ D : Fin q → Finset (ZMod p),
      (∀ i, (D i).card ≤ ⌈(p : ℝ)^((9 : ℝ)/10)⌉₊) →
      (univ.filter fun x : Fin b → ZMod p =>
        (7 : ℝ)/100*q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ)).card ≤ B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.logb 2 H ≤ Real.logb 2 p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (32 : ℝ)/100 * (shannon w / Real.log 2 - Real.logb 2 (1 + b * Real.log p) -
      Real.logb 2 (100*(B : ℝ)) - Real.logb 2 p) -
        ((b : ℝ)*Real.logb 2 p/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann / Real.log 2 - ∑ x, w x * ((ρ x).vonNeumann / Real.log 2) := by
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : Real.log H ≤ Real.log p / 2 := by
    unfold Real.logb at small
    rwa [div_right_comm, div_le_div_iff_of_pos_right logPos] at small
  have h := div_le_div_of_nonneg_right
    (Nonadditivity.SMRows.word_information hp large hq hB f lists w hw hs ρ
      E pos contractive H hH hsmall packing) logPos.le
  calc
    _ ≤ ((DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann) / Real.log 2 := by
      convert h using 1
      unfold Real.logb
      ring
    _ = _ := by simp only [sub_div, Finset.sum_div, mul_div_assoc]

/-- The row-query inequality with the finite overhead stated in the manuscript. -/
theorem Nonadditivity.SMRows.word_information_manuscript_bits
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 10^8 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : ∀ D : Fin q → Finset (ZMod p),
      (∀ i, (D i).card ≤ ⌈(p : ℝ)^((9 : ℝ)/10)⌉₊) →
      (univ.filter fun x : Fin b → ZMod p =>
        (7 : ℝ)/100*q ≤ ((univ.filter fun i => f i x ∈ D i).card : ℝ)).card ≤ B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.logb 2 H ≤ Real.logb 2 p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (32 : ℝ)/100 * (shannon w / Real.log 2 - Real.logb 2 (4 * (1 + b * Real.logb 2 p)) -
      Real.logb 2 (B : ℝ) - Real.logb 2 p) -
        ((b : ℝ)*Real.logb 2 p/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann / Real.log 2 - ∑ x, w x * ((ρ x).vonNeumann / Real.log 2) := by
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : Real.log H ≤ Real.log p / 2 := by
    unfold Real.logb at small
    rwa [div_right_comm, div_le_div_iff_of_pos_right logPos] at small
  have h := div_le_div_of_nonneg_right
    (Nonadditivity.SMRows.word_information_sharp hp large hq hB f lists w hw hs ρ
      E pos contractive H hH hsmall packing) logPos.le
  have alphabet : Real.log (p:ℝ) ≤ Real.logb 2 p := by
    rw [Real.logb, le_div_iff₀ logPos]
    exact mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast hp.le))
      (le_of_lt (by linarith only [Real.log_two_lt_d9] : Real.log 2 < 1))
  have cost := Real.log_le_log (show (0:ℝ) < 1 + b * Real.log p by positivity)
    (show 1 + (b:ℝ) * Real.log p ≤ 4*(1+b*Real.logb 2 p) by
      nlinarith only [mul_le_mul_of_nonneg_left alphabet (Nat.cast_nonneg b),
        mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg (by exact_mod_cast hp.le) : 0 ≤ Real.log (p:ℝ))])
  calc
    _ ≤ ((DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann) / Real.log 2 := by
      apply le_trans _ h
      have bound := div_le_div_of_nonneg_right cost logPos.le
      unfold Real.logb at *
      ring_nf at bound ⊢
      linarith only [bound]
    _ = _ := by simp only [sub_div, Finset.sum_div, mul_div_assoc]
