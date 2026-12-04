import Mathlib.Analysis.SpecialFunctions.Log.Base
import CapacityGap.SMUniformRowsSSA
import CapacityGap.SMUniformRowsDepth
import CapacityGap.SMWeightedTranscript
import CapacityGap.SMWeightedTestFiber
import CapacityGap.SMWeightedMixture
import CapacityGap.SMWeightedBlock

/-! Weighted row recovery controls each posterior support, while the packing condition
controls conditional entropy given the memory. Their difference gives the row-query bound. -/

noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B : ℕ}

private theorem wide_row_margin (hp : 1 < p) {H : ℝ} (big : 336 ≤ Real.log p)
    (hH : Real.log H ≤ Real.log p/2) : 0.424*Real.log p + Real.log H + Real.log 2 ≤
    (0.93*Real.log p-Real.log 2)*(1-1/(p:ℝ)) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have sqrtlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pp)
  rw [Real.log_sqrt pp.le] at sqrtlog
  have largeRoot : 169 ≤ Real.sqrt p := by linarith only [big,sqrtlog]
  have largeP : 10000 ≤ (p:ℝ) := by
    nlinarith only [largeRoot,mul_self_le_mul_self (by norm_num : (0:ℝ)≤169) largeRoot,Real.sq_sqrt pp.le]
  have recip : 1/(p:ℝ) ≤ 1/10000 := (div_le_iff₀ pp).mpr (by linarith only [largeP])
  have cpos : 0 ≤ 0.93*Real.log p-Real.log 2 := by linarith only [big,Real.log_two_lt_d9]
  have loss := mul_le_mul_of_nonneg_left recip cpos
  linarith only [big,hH,loss,Real.log_two_lt_d9]

/-- The input is uniform on s. The classical lower bound and the conditional
entropy upper bound refer to precisely the same randomly selected row tuple
and the same quantum register. -/
private theorem wide_transcript_gain (hp : 1 < p) (hq : 0 < q)
    (hbig : 336 ≤ Real.log p) (cardY : Fintype.card Y = p)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (ρ : X → DensityMatrix d) (E : Fin q → Y → Matrix d d ℂ)
    (lo : ∀ i y, 0 ≤ E i y) (hi : ∀ i y, E i y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (smallH : Real.log H ≤ Real.log p/2)
    (pack : ∀ i, ∑ y, E i y ≤ H • (1 : Matrix d d ℂ))
    (s : Finset X) (hs : s.Nonempty) (ℓ : ℕ) (depth : ∀ j<ℓ,p^j*B*p ≤ s.card) :
    (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*Real.log p) -
      ∑ x ∈ s, ((Real.log p - Real.log H) / q)*(∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re)))
      ≤ fiberInformation ρ s := by
  let L := Real.log p
  let V := L - Real.log H
  let e (i : Fin q) (x : X) := 1-((ρ x).matrix * E i (f i x)).trace.re
  let cost (x : X) := (V/q)*(∑ i,e i x)
  let C := (∑ r : Fin ℓ → Fin q, rowConditional (answers f r) ρ s)/(q:ℝ)^ℓ
  let A := (∑ r : Fin ℓ → Fin q, shannon (prob (fun _ => 1) s (answers f r)))/(q:ℝ)^ℓ
  have tested (i : Fin q) : rowConditional (f i) ρ s ≤
      s.card*(Real.log H + Real.log 2) + V*(∑ x ∈ s,e i x) := by
    have hi  := weighted_tested_fiber ρ s (f i) (E i) (lo i) (hi i) H hH (pack i)
    rw [cardY] at hi
    rw [rowConditional_eq]
    dsimp only [V,L,e]
    linarith only [hi]
  have root : (∑ i, rowConditional (f i) ρ s)/(q:ℝ) ≤
      s.card*(Real.log H + Real.log 2) + (∑ x ∈ s,cost x) := by
    have all := Finset.sum_le_sum (s:=univ) (fun i _ => tested i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at all
    have charge : (q:ℝ)*(∑ x ∈ s,cost x) = V*(∑ i, ∑ x ∈ s,e i x) := by
      dsimp only [cost]
      rw [← Finset.mul_sum,Finset.sum_comm,←mul_assoc]
      field_simp
    apply (div_le_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
    linarith only [all,charge]
  have klass : (0.93*L-Real.log 2)*(1-1/(p:ℝ))*(ℓ:ℝ) ≤ A :=
    weighted_transcript_entropy hbig hp hq cardY f recovers s hs ℓ depth
  have condition : C ≤ (ℓ:ℝ)*((∑ i,rowConditional (f i) ρ s)/(q:ℝ)) :=
    transcript_conditional_le f hq ρ s ℓ
  have dpi : s.card*A-C ≤ fiberInformation ρ s := transcript_information f hq ρ s ℓ
  have coef := mul_le_mul_of_nonneg_left (wide_row_margin hp hbig smallH)
    (show 0≤(s.card:ℝ)*(ℓ:ℝ) by positivity)
  change (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*L) - ∑ x ∈ s,cost x) ≤ _
  change (s.card:ℝ)*ℓ*((0.424:ℝ)*L + Real.log H + Real.log 2) ≤
    (s.card:ℝ)*ℓ*((0.93*L-Real.log 2)*(1-1/(p:ℝ))) at coef
  linarith only [coef,dpi,condition,mul_le_mul_of_nonneg_left klass (Nat.cast_nonneg (α:=ℝ) s.card),
    mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) ℓ)]

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B b : ℕ}

/-- Uniform support step in the row-query proof. The quantum system, tests, and set of words are
fixed throughout the independent row draws. Only the uniformity of the word
law on this set is used. -/
private theorem wide_support_information (hp : 1 < p) (hq : 0 < q) (hB : 0 < B)
    (hbig : 336 ≤ Real.log p) (cardY : Fintype.card Y = p) (words : Fintype.card X ≤ p^b)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (ρ : X → DensityMatrix d) (E : Fin q → Y → Matrix d d ℂ)
    (lo : ∀ i y, 0 ≤ E i y) (hi : ∀ i y, E i y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (smallH : Real.log H ≤ Real.log p/2)
    (pack : ∀ i, ∑ y, E i y ≤ H • (1 : Matrix d d ℂ)) (s : Finset X) (hs : s.Nonempty) :
    (0.424:ℝ)*(Real.log s.card - Real.log (B:ℝ) - Real.log p)
       - ((b:ℝ)*(Real.log p-Real.log H)/q) * (∑ x, Bell.uniformOn s x *
         (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))) ≤
      (DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
        - ∑ x, Bell.uniformOn s x*(ρ x).vonNeumann := by
  let L := Real.log p
  let V := L - Real.log H
  let cost (x : X) := (V/q)*(∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re))
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hp.le)
  have costpos (x : X) : 0 ≤ cost x := by
    apply mul_nonneg (div_nonneg (show 0≤V by dsimp [V]; linarith only [hL,smallH]) (Nat.cast_nonneg _))
    apply Finset.sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    simpa only [Matrix.mul_one, (ρ x).normalized, Complex.one_re] using
      Affinity.trace_mono _ (ρ x).positive (hi i (f i x))
  obtain ⟨ℓ,hb,rangeLog,depth⟩ := query_depth hp hB hs.card_pos ((Finset.card_le_univ s).trans words)
  have bound := wide_transcript_gain hp hq hbig cardY f recovers ρ E lo hi H hH
    smallH pack s hs ℓ depth
  let χ := (DensityMatrix.mixture (Bell.uniformOn s) (uniform_nonneg s) (Bell.uniform_sums_one s hs) ρ).vonNeumann
        - ∑ x, Bell.uniformOn s x*(ρ x).vonNeumann
  rw [fiberInformation_uniform ρ s hs] at bound
  change (ℓ:ℝ)*((s.card:ℝ)*((0.424:ℝ)*L) - ∑ x ∈ s, cost x) ≤ s.card*χ at bound
  have sc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have charge : (∑ x ∈ s, cost x) = s.card * (∑ x, Bell.uniformOn s x * cost x) := by
    rw [uniform_average,mul_div_cancel₀ _ sc.ne']
  rw [charge] at bound
  have step : (0.424:ℝ)*(ℓ*L) - ℓ*(∑ x, Bell.uniformOn s x * cost x) ≤ χ := by
    apply (mul_le_mul_iff_of_pos_left sc).mp
    linarith only [bound]
  have posmean := Finset.sum_nonneg (s:=univ) (fun x _ => mul_nonneg (uniform_nonneg s x) (costpos x))
  have bcost := mul_le_mul_of_nonneg_right (show (ℓ:ℝ) ≤ b by exact_mod_cast hb) posmean
  have replace : (0.424:ℝ)*(Real.log s.card - Real.log (B:ℝ) - L) -
      b*(∑ x, Bell.uniformOn s x * cost x) ≤ χ := by
    linarith only [rangeLog,step,bcost]
  have mean : (∑ x, Bell.uniformOn s x * cost x) =
      (V/q) * ∑ x, Bell.uniformOn s x * (∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by dsimp [cost]; ring
  rw [mean] at replace
  simpa only [V, L, mul_div_assoc, mul_assoc] using replace

end Nonadditivity.SMUniformRows

open Finset Nonadditivity Nonadditivity.Entropy
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- SM, information from independent row queries. The alphabet contains all
words of length b. The tests are applied to the word's conditional state and
the entropy on the right is the Holevo information in nats. -/
theorem Nonadditivity.SMRows.wide_word_information
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 336 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : NonadditiveList.WeightedRecovers f p B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.log H ≤ Real.log p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (0.424 : ℝ) * (shannon w - Real.log (1 + b * Real.log p) -
      Real.log (B : ℝ) - Real.log p) -
        ((b : ℝ)*(Real.log p-Real.log H)/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann := by
  classical
  refine SMRows.weighted_word_uniform w hw hs ρ (Real.log p-Real.log H)
    (fun i x => 1-((ρ x).matrix * E i (f i x)).trace.re) (fun S hS => ?_)
  have recovered : NonadditiveList.WeightedRecovers f p B := lists
  have alphabet : Fintype.card (ZMod p) = p := ZMod.card p
  have words : Fintype.card (Fin b → ZMod p) ≤ p^b := by simp [ZMod.card]
  exact SMUniformRows.wide_support_information hp hq hB large alphabet words f recovered
    ρ E pos contractive H hH small packing S hS

namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical MatrixOrder ComplexOrder

theorem wide_block_information {p m n B : ℕ} [Fact p.Prime] {t : ℝ}
    {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]
    (hL : (336:ℝ) ≤ Real.log p) (hB : 0 < B) (k : ℝ) (hk : 1 ≤ k)
    (hsmall : Real.log k ≤ Real.log p / 2) (b q : Fin n → ℕ) (reg : Finset (Fin n)) (hq : ∀ j ∈ reg, 0 < q j)
    (hb : ∀ j,b j ≤ m) (ratio : ∀ j ∈ reg,(b j : ℝ) ≤ 1.07*t*q j) (ht : 0 ≤ t)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (f : ∀ j, X → Fin (b j) → ZMod p) (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (g : ∀ j, Fin (q j) → (Fin (b j) → ZMod p) → ZMod p)
    (E : ∀ j, Fin (q j) → ZMod p → Matrix d d ℂ)
    (h₀ : ∀ j i y,0 ≤ E j i y) (h₁ : ∀ j i y, E j i y ≤ 1)
    (pack : ∀ j ∈ reg,∀ i, ∑ y,E j i y ≤ k • (1 : Matrix d d ℂ))
    (recover : ∀ j ∈ reg, NonadditiveList.WeightedRecovers (g j) p B) :
    0.424 * shannon w -
        ((n:ℝ)*(0.424*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p))
          + (regᶜ.card:ℝ)*(0.424*m*Real.log p)) -
        1.07*t*(Real.log p-Real.log k)*(∑ j, ∑ i, ∑ x,w x*(1-((ρ x).matrix*E j i (g j i (f j x))).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  apply weighted_block_of_word (Real.log p-Real.log k) (by linarith only [hsmall,hL]) hB b q reg hq hb ratio ht w hw hs ρ f inj g E h₁
  intro j hj v hv sumv σ
  exact wide_word_information (Fact.out : p.Prime).one_lt hL (hq j hj) hB (g j) (recover j hj)
    v hv sumv σ (E j) (h₀ j) (h₁ j) k hk hsmall (pack j hj)

end Nonadditivity.SMRows

theorem Nonadditivity.SMRows.wide_word_information_bits
    {p b q B : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (hp : 1 < p) (large : 336 ≤ Real.log p) (hq : 0 < q) (hB : 0 < B)
    (f : Fin q → (Fin b → ZMod p) → ZMod p)
    (lists : ∀ ν : Fin q → ZMod p → ℝ, (∀ i y, 0 ≤ ν i y) → (∀ i, ∑ y, ν i y = 1) →
      (univ.filter fun x => (2*(p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, ν i (f i x)).card ≤ B)
    (w : (Fin b → ZMod p) → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (ρ : (Fin b → ZMod p) → DensityMatrix d)
    (E : Fin q → ZMod p → Matrix d d ℂ) (pos : ∀ i s, 0 ≤ E i s)
    (contractive : ∀ i s, E i s ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (small : Real.logb 2 H ≤ Real.logb 2 p/2)
    (packing : ∀ i, ∑ s, E i s ≤ H • (1 : Matrix d d ℂ)) :
    (0.424 : ℝ) * (shannon w / Real.log 2 - Real.logb 2 (1 + b * Real.logb 2 p) -
      Real.logb 2 (B : ℝ) - Real.logb 2 p) -
        ((b : ℝ)*Real.logb 2 ((p:ℝ)/H)/q) * (∑ i, ∑ x, w x * (1-((ρ x).matrix * E i (f i x)).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann / Real.log 2 - ∑ x, w x * ((ρ x).vonNeumann / Real.log 2) := by
  rw [Real.logb_div (by exact_mod_cast (show p≠0 by omega)) (by linarith only [hH])]
  have logPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : Real.log H ≤ Real.log p / 2 := by
    unfold Real.logb at small
    rwa [div_right_comm, div_le_div_iff_of_pos_right logPos] at small
  have h := div_le_div_of_nonneg_right
    (Nonadditivity.SMRows.wide_word_information hp large hq hB f lists w hw hs ρ
      E pos contractive H hH hsmall packing) logPos.le
  have alphabet : Real.log (p:ℝ) ≤ Real.logb 2 p := by
    rw [Real.logb, le_div_iff₀ logPos]
    exact mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast hp.le))
      (le_of_lt (by linarith only [Real.log_two_lt_d9] : Real.log 2 < 1))
  have cost := Real.log_le_log (show (0:ℝ) < 1 + b * Real.log p by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left alphabet (Nat.cast_nonneg b)) 1)
  calc
    _ ≤ ((DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x, w x * (ρ x).vonNeumann) / Real.log 2 := by
      apply le_trans _ h
      have bound := div_le_div_of_nonneg_right cost logPos.le
      unfold Real.logb at *
      ring_nf at bound ⊢
      linarith only [bound]
    _ = _ := by simp only [sub_div, Finset.sum_div, mul_div_assoc]

