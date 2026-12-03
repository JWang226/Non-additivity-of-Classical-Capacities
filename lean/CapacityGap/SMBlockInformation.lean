import CapacityGap.SMRowBlockBounds
import CapacityGap.SMRowQuery

/-! Averaging the independent-row estimate over block prefixes of the same cq state. -/
noncomputable section
namespace Nonadditivity.SMRows
open Entropy Finset
open scoped Classical MatrixOrder ComplexOrder

theorem block_information {p m n B : ℕ} [Fact p.Prime] {t : ℝ}
    {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d] [Nonempty d]
    (hL : (10^8:ℝ) ≤ Real.log p) (hB : 0 < B) (k : ℝ) (hk : 1 ≤ k)
    (hsmall : Real.log k ≤ Real.log p / 2) (b q : Fin n → ℕ) (reg : Finset (Fin n)) (hq : ∀ j ∈ reg, 0 < q j)
    (hb : ∀ j,b j ≤ m) (ratio : ∀ j ∈ reg,(b j : ℝ) ≤ 8*t*q j) (ht : 0 ≤ t)
    (w : X → ℝ) (hw : ∀ x,0≤w x) (hs : ∑ x,w x=1) (ρ : X → DensityMatrix d)
    (f : ∀ j, X → Fin (b j) → ZMod p) (inj : ∀ x y,(∀ j,f j x=f j y) → x=y)
    (g : ∀ j, Fin (q j) → (Fin (b j) → ZMod p) → ZMod p)
    (E : ∀ j, Fin (q j) → ZMod p → Matrix d d ℂ)
    (h₀ : ∀ j i y,0 ≤ E j i y) (h₁ : ∀ j i y, E j i y ≤ 1)
    (pack : ∀ j ∈ reg,∀ i, ∑ y,E j i y ≤ k • (1 : Matrix d d ℂ))
    (recover : ∀ j ∈ reg, NonadditiveList.Recovers (g j) p B) :
    0.32 * shannon w -
        ((n:ℝ)*(0.32*(Real.log (1+(m:ℝ)*Real.log p)+Real.log (B:ℝ)+Real.log p))
          + (regᶜ.card:ℝ)*(0.32*m*Real.log p)) -
        8*t*Real.log p*(∑ j, ∑ i, ∑ x,w x*(1-((ρ x).matrix*E j i (g j i (f j x))).trace.re)) ≤
      (DensityMatrix.mixture w hw hs ρ).vonNeumann - ∑ x,w x*(ρ x).vonNeumann := by
  apply block_of_word hB b q reg hq hb ratio ht w hw hs ρ f inj g E h₁
  intro j hj v hv sumv σ
  rw [show (0.32:ℝ) = 32/100 by norm_num]
  exact word_information_sharp (Fact.out : p.Prime).one_lt hL (hq j hj) hB (g j) (recover j hj)
    v hv sumv σ (E j) (h₀ j) (h₁ j) k hk hsmall (pack j hj)

end Nonadditivity.SMRows
