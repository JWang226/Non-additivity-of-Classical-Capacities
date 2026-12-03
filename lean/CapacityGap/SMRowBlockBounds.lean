import CapacityGap.SMRowBlocks
import CapacityGap.NonadditiveListRecovery

noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset TreeBudget PosteriorEntropy
open scoped Classical MatrixOrder ComplexOrder

/-- Expected word information after applying the one-block row lemma on each
positive-mass prefix. Exceptional blocks cost their entire classical entropy. -/
theorem block_of_word {p m n B : ℕ} [Fact p.Prime] {t : ℝ}
    {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]
    (hB : 0 < B) (b q : Fin n → ℕ) (reg : Finset (Fin n)) (hq : ∀ j ∈ reg, 0 < q j)
    (hb : ∀ j,b j ≤ m) (ratio : ∀ j ∈ reg,(b j : ℝ) ≤ 8*t*q j) (ht : 0 ≤ t)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (f : ∀ j, X → Fin (b j) → ZMod p) (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (g : ∀ j, Fin (q j) → (Fin (b j) → ZMod p) → ZMod p)
    (E : ∀ j, Fin (q j) → ZMod p → Matrix d d ℂ)
    (h₁ : ∀ j i y, E j i y ≤ 1)
    (singleBlock : ∀ j ∈ reg, ∀ (v : (Fin (b j) → ZMod p) → ℝ)
      (hv : ∀ x,0≤v x) (sumv : ∑ x,v x=1) (σ : (Fin (b j) → ZMod p) → DensityMatrix d),
      0.32*(shannon v - Real.log (1+(b j:ℝ)*Real.log p) - Real.log (B:ℝ) - Real.log p)
        - ((b j:ℝ)*Real.log p/q j)*(∑ i, ∑ x,v x*(1-( (σ x).matrix * E j i (g j i x)).trace.re)) ≤
      (DensityMatrix.mixture v hv sumv σ).vonNeumann - ∑ x,v x*(σ x).vonNeumann) :
    0.32 * shannon w -
        ((n:ℝ)*(0.32*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p))
          + (regᶜ.card:ℝ)*(0.32*m*Real.log p)) -
        8*t*Real.log p*(∑ j, ∑ i, ∑ x,w x*(1-((ρ x).matrix*E j i (g j i (f j x))).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  let L := Real.log (p:ℝ)
  let A := 0.32*(Real.log (1+(m:ℝ)*L)+Real.log (B:ℝ)+L)
  let e (j : Fin n) (i : Fin (q j)) (x : X) := 1-((ρ x).matrix*E j i (g j i (f j x))).trace.re
  let cost (j : Fin n) (x : X) := A + (if j∈reg then 0 else 0.32*m*L) + (8*t*L)*∑ i,e j i x
  have Lpos : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have Ap : 0 ≤ A := by
    have a : 0 ≤ Real.log (1+(m:ℝ)*L)  := Real.log_nonneg (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) Lpos])
    have b' : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by
      have pos : (1:ℝ) ≤ B := by exact_mod_cast hB
      linarith)
    dsimp [A]; positivity
  have ep (j i x) : 0 ≤ e j i x := by
    have z := Affinity.trace_mono _ (ρ x).positive (h₁ j i (g j i (f j x)))
    simpa [e, (ρ x).normalized] using sub_nonneg.mpr z
  have localBound (j : Fin n) (s : Finset X) (positive : 0 < mass w s) := by
    let v := prob w s (f j)
    let σ (y) := posterior w hw ρ (cell s (f j) y)
    have hsum := prob_sum w s (f j) positive
    have hpos := prob_pos w hw s (f j)
    have avg := average_children w hw ρ s (f j) positive
    have C : (∑ x ∈ s,w x * cost j x) =
        mass w s * (A+(if j∈reg then 0 else 0.32*m*L)) +
        (8*t*L) * ∑ i, ∑ x ∈ s,w x * e j i x := by
      simp only [cost,mul_add,sum_add_distrib,← sum_mul,mass]
      congr 1
      rw [sum_comm (s:=univ) (t:=s)]
      simp only [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro i _
      ring
    have charge := mul_nonneg (show 0≤8*t*L by positivity)
      (sum_nonneg (s:=univ) (fun i _ => sum_nonneg (s:=s) fun x _ => mul_nonneg (hw x) (ep j i x)))
    by_cases hj : j∈reg
    · have info := singleBlock j hj v hpos hsum σ
      change (DensityMatrix.mixture v hpos hsum σ) = posterior w hw ρ s at avg
      rw [avg] at info
      have scale := mul_le_mul_of_nonneg_left info positive.le
      let err := ∑ i, ∑ x ∈ s,w x*e j i x
      have errpos : 0≤err := sum_nonneg fun i _ => sum_nonneg fun x _ => mul_nonneg (hw x) (ep j i x)
      have book : mass w s * (∑ i,∑ y,v y*(1-((σ y).matrix*E j i (g j i y)).trace.re)) = err := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => BlockRecovery.posterior_test_error w hw ρ s (f j) (g j i) (E j i) positive
      have coef : (b j : ℝ)*L/q j ≤ 8*t*L := (div_le_iff₀ (Nat.cast_pos.mpr (hq j hj))).mpr (by
        have z := mul_le_mul_of_nonneg_right (ratio j hj) Lpos
        linarith only [z])
      have logBound : Real.log (1+(b j:ℝ)*L) ≤ Real.log (1+(m:ℝ)*L) := by
        apply Real.log_le_log (by positivity)
        gcongr
        exact hb j
      have extra := mul_le_mul_of_nonneg_left logBound positive.le
      have errCost := mul_le_mul_of_nonneg_right coef errpos
      have final : mass w s*(0.32*shannon v -
          ((posterior w hw ρ s).vonNeumann - ∑ y,v y*(σ y).vonNeumann)) ≤ ∑ x ∈ s,w x*cost j x := by
        rw [C,if_pos hj,add_zero]
        change _ ≤ mass w s*A + (8*t*L)*err
        change mass w s*(0.32*(shannon v - Real.log (1+(b j:ℝ)*L) - Real.log (B:ℝ) - L) -
          ((b j:ℝ)*L/q j)*(∑ i, ∑ y,v y*(1-((σ y).matrix*E j i (g j i y)).trace.re))) ≤ _ at scale
        rw [mul_sub, mul_left_comm (mass w s) ((b j:ℝ)*L/q j),book] at scale
        dsimp only [A]
        linarith only [scale,extra,errCost]
      exact final
    · have cardinal : Real.log (Fintype.card (Fin (b j) → ZMod p)) ≤ (m:ℝ)*L := by
        simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Real.log_pow]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb j) Lpos
      have ent := (shannon_le_log_card v hpos hsum).trans cardinal
      have conc := EntropyMixtures.densityMatrix_mixture_entropy_concave v hpos hsum σ
      change DensityMatrix.mixture v hpos hsum σ = posterior w hw ρ s at avg
      rw [avg] at conc
      have final : mass w s*(0.32*shannon v -
          ((posterior w hw ρ s).vonNeumann - ∑ y,v y*(σ y).vonNeumann)) ≤ ∑ x ∈ s,w x*cost j x := by
        rw [C,if_neg hj]
        linarith only [mul_le_mul_of_nonneg_left ent positive.le,
          mul_le_mul_of_nonneg_left conc positive.le,mul_nonneg positive.le Ap,charge]
      exact final
  have full := prefix_information (fun j => Fin (b j) → ZMod p) f inj w hw hs ρ cost localBound
  have counts : (∑ j : Fin n, if j∈reg then (0:ℝ) else 0.32*m*L) = (regᶜ.card:ℝ)*(0.32*m*L) := by
    calc
      _ = ∑ j : Fin n, if j∈regᶜ then 0.32*m*L else 0 := by simp only [mem_compl,ite_not]
      _ = _ := by
        rw [← sum_filter, show univ.filter (fun j => j∈regᶜ) = regᶜ from by ext; simp]
        simp
  have totalCost : (∑ x,w x*∑ j,cost j x) =
      (n:ℝ)*A+(regᶜ.card:ℝ)*(0.32*m*L)+(8*t*L)*(∑ j,∑ i,∑ x,w x*e j i x) := by
    simp only [cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,counts,
      mul_add,← sum_mul,hs,one_mul]
    congr 1
    simp only [mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun x j => ∑ i,w x*(8*t*L*e j i x))]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    ring
  rw [totalCost] at full
  change 0.32*shannon w - ((n:ℝ)*A+(regᶜ.card:ℝ)*(0.32*m*L)) -
    8*t*L*(∑ j,∑ i,∑ x,w x*e j i x) ≤ _
  linarith only [full]

end Nonadditivity.SMRows
