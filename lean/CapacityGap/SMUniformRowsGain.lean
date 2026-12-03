import CapacityGap.SMUniformRowsSSA
import CapacityGap.SMRowTranscriptEntropy

/-! Combination of the two transcript entropy estimates in Step 2. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy Channels PosteriorEntropy
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {X Y d : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] [Fintype d] [DecidableEq d] [Nonempty d] {p q B : ℕ}

private theorem row_margin (hp : 1 < p) {H : ℝ} (hbig : 10^8 ≤ Real.log p)
    (hH : Real.log H ≤ Real.log p/2) : (32/100:ℝ)*Real.log p + Real.log H + Real.log 2 ≤
    (828/1000:ℝ)*(1 - 100/(p:ℝ))*Real.log p := by
  have pos : (0:ℝ)<p := by exact_mod_cast (show 0 < p by omega)
  have reciproc : 100/(p:ℝ) ≤ 1/1000 := (div_le_iff₀ pos).mpr (by
    linarith only [hbig,Real.log_le_sub_one_of_pos pos])
  have logpos : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.le)
  have loss := mul_le_mul_of_nonneg_right reciproc logpos
  linarith only [hbig,hH,loss,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- The input is uniform on s. The classical lower bound and the conditional
entropy upper bound refer to precisely the same randomly selected row tuple
and the same quantum register. -/
theorem independent_transcript_gain (hp : 1 < p) (hq : 0 < q) (hB : 0 < B)
    (hbig : 10^8 ≤ Real.log p) (cardY : Fintype.card Y = p)
    (f : Fin q → X → Y) (recovers : NonadditiveList.Recovers f p B)
    (ρ : X → DensityMatrix d) (E : Fin q → Y → Matrix d d ℂ)
    (lo : ∀ i y, 0 ≤ E i y) (hi : ∀ i y, E i y ≤ 1)
    (H : ℝ) (hH : 1 ≤ H) (smallH : Real.log H ≤ Real.log p/2)
    (pack : ∀ i, ∑ y, E i y ≤ H • (1 : Matrix d d ℂ))
    (s : Finset X) (hs : s.Nonempty) (ℓ : ℕ) (depth : ∀ j<ℓ,p^j*B*p ≤ s.card) :
    (ℓ:ℝ)*((s.card:ℝ)*((32/100:ℝ)*Real.log p) -
      ∑ x ∈ s, (Real.log p / q)*(∑ i, (1 - ((ρ x).matrix * E i (f i x)).trace.re)))
      ≤ fiberInformation ρ s := by
  let L := Real.log p
  let e (i : Fin q) (x : X) := 1-((ρ x).matrix * E i (f i x)).trace.re
  let cost (x : X) := (L/q)*(∑ i,e i x)
  let C := (∑ r : Fin ℓ → Fin q, rowConditional (answers f r) ρ s)/(q:ℝ)^ℓ
  let A := (∑ r : Fin ℓ → Fin q, shannon (prob (fun _ => 1) s (answers f r)))/(q:ℝ)^ℓ
  have tested (i : Fin q) : rowConditional (f i) ρ s ≤
      s.card*(Real.log H + Real.log 2) + L*(∑ x ∈ s,e i x) := by
    have hi := tested_fiber ρ s (f i) (E i) (lo i) (hi i) H hH (pack i)
    rw [cardY] at hi
    rw [rowConditional_eq]
    dsimp only [L,e]
    linarith only [hi]
  have root : (∑ i, rowConditional (f i) ρ s)/(q:ℝ) ≤
      s.card*(Real.log H + Real.log 2) + (∑ x ∈ s,cost x) := by
    have all := Finset.sum_le_sum (s:=univ) (fun i _ => tested i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at all
    have charge : (q:ℝ)*(∑ x ∈ s,cost x) = L*(∑ i, ∑ x ∈ s,e i x) := by
      dsimp only [cost]
      rw [← Finset.mul_sum,Finset.sum_comm,←mul_assoc]
      field_simp
    apply (div_le_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
    linarith only [all,charge]
  have klass : (828/1000:ℝ)*(1-100/(p:ℝ))*(ℓ:ℝ)*L ≤ A :=
    transcript_entropy_lower hp hq hB cardY f recovers s hs ℓ depth
  have condition : C ≤ (ℓ:ℝ)*((∑ i,rowConditional (f i) ρ s)/(q:ℝ)) :=
    transcript_conditional_le f hq ρ s ℓ
  have dpi : s.card*A-C ≤ fiberInformation ρ s := transcript_information f hq ρ s ℓ
  have coef := mul_le_mul_of_nonneg_left (row_margin hp hbig smallH)
    (show 0≤(s.card:ℝ)*(ℓ:ℝ) by positivity)
  change (ℓ:ℝ)*((s.card:ℝ)*((32/100:ℝ)*L) - ∑ x ∈ s,cost x) ≤ _
  change (s.card:ℝ)*ℓ*((32/100:ℝ)*L + Real.log H + Real.log 2) ≤
    (s.card:ℝ)*ℓ*((828/1000:ℝ)*(1-100/(p:ℝ))*L) at coef
  linarith only [coef,dpi,condition,mul_le_mul_of_nonneg_left klass (Nat.cast_nonneg (α:=ℝ) s.card),
    mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) ℓ)]

end Nonadditivity.SMUniformRows
