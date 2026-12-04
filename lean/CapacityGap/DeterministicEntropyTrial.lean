import CapacityGap.DeterministicEntropyPhysical
import CapacityGap.NonadditiveMeanCore

/-! Masks, query indices, and normalized rates for a Fourier ensemble on a
heterogeneous sequence of blocks. Each block uses its own core completion. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open LocalChart PhysicalSprinkling SprinkledMask RegularMasks
open MaskDerivative Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool

def completion (b : Mask) := sites (coreMask A b)
theorem completion_bits (b : Mask) : bits (completion A b)=coreMask A b := bits_sites _

theorem contains (b : Mask) : sites b ⊆ completion A b := by
  intro i hi
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h := (A j).contains (sectionMask b j) (a:=i)
  have hit := h (by simpa only [Collision.trueSites,sectionMask,sites,mem_filter,mem_univ,true_and] using hi)
  simpa only [completion,sites,mem_filter,mem_univ,true_and,core_at,localMask,bits,
    decide_eq_true_eq] using hit

theorem completion_card (b : Mask) :
    (completion A b).card = ∑ j, ((A j).C (sectionMask b j)).card := by
  unfold completion sites
  rw [count_blocks]
  simp only [core_at,localMask,bits,decide_eq_true_eq, filter_mem_eq_inter, univ_inter]

theorem completion_mean (l : ℝ) :
    mean (NonadditiveMeanCore.added (completion A)) l =
      ∑ j, mean (NonadditiveMeanCore.added (A j).C) l := by
  have point (b : Mask) : NonadditiveMeanCore.added (completion A) b =
      ∑ j, NonadditiveMeanCore.added (A j).C (sectionMask b j) := by
    have card : (Collision.trueSites b).card = ∑ j, (Collision.trueSites (sectionMask b j)).card :=
      count_blocks (fun i => b i=true)
    unfold NonadditiveMeanCore.added
    have inc : Collision.trueSites b ⊆ completion A b := contains A b
    rw [Nat.cast_sub (card_le_card inc), completion_card, card]
    simp_rw [Nat.cast_sub (card_le_card ((A _).contains _))]
    push_cast
    rw [sum_sub_distrib]
  have commute (f : Fin n → Mask → ℝ) :
      mean (fun b => ∑ j, f j b) l = ∑ j, mean (f j) l := by
    simp only [mean, mul_sum]
    rw [sum_comm]
  rw [show NonadditiveMeanCore.added (completion A) =
      (fun b => ∑ j, NonadditiveMeanCore.added (A j).C (sectionMask b j)) from funext point, commute]
  exact sum_congr rfl (fun j _ => BlockAveraging.marginal _ j l)

theorem sum_rows (b c : Mask) (h : Fin (n*m) → ℝ) :
    (∑ j, ∑ i : Fin (q A b c j), h (rowIndex A b c j i)) =
      ∑ k, if joinMask (coreMask A b) c k then 0 else h k := by
  let T (k : Fin (n*m)) := if joinMask (coreMask A b) c k then 0 else h k
  change _=∑ k, T k
  rw [←finProdFinEquiv.sum_comp T,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [show (∑ i : Fin (q A b c j), h (rowIndex A b c j i)) =
    ∑ i, if color A b c j i=2 then h (finProdFinEquiv (j,i)) else 0 from
      by
        let S := SchurRectangle.positions (color A b c j) 2
        let e := (S.orderIsoOfFin rfl).toEquiv
        calc
          _ = ∑ z : S, h (finProdFinEquiv (j,z.val)) := e.sum_comp _
          _ = ∑ i ∈ S, h (finProdFinEquiv (j,i)) :=
            Finset.sum_coe_sort S (fun i => h (finProdFinEquiv (j,i)))
          _ = _ := Finset.sum_filter ..]
  apply sum_congr rfl
  intro i _
  simp only [T,joinMask,core_at,color,RegularMasks.color,sectionMask]
  by_cases h₁ : localMask A b j i=true <;> by_cases h₂ : c (finProdFinEquiv (j,i))=true <;> simp [h₁,h₂]

abbrev Assignment := (b c : Mask) → Physical.Record A b c

namespace Assignment
variable {A} (R : Assignment A)
def wordRate (l t : ℝ) := joint l t (fun b c => Entropy.shannon (R b c).prob) / ((n*m:ℕ):ℝ)
def infoRate (l t : ℝ) := joint l t (fun b c => (R b c).information) / ((n*m:ℕ):ℝ)
def errorRate (l t : ℝ) := joint l t (fun b c => ∑ j, ∑ i, (R b c).error j i) / ((n*m:ℕ):ℝ)
def Packed (k : ℝ) : Prop := ∀ b c,
  (∀ j i y, 0 ≤ (R b c).effect j i y ∧ (R b c).effect j i y ≤ 1) ∧
  (∀ j i, ∑ y, (R b c).effect j i y ≤ k • 1)
end Assignment

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
variable (h₂ : (2:ZMod p)≠0) (Y : CoreTensor.Representation (F A) d)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
abbrev system := SprinklingChart.system (F A) (alternating A) (nonsingular A) h₂ Y hd

end Nonadditivity.DeterministicEntropy.Physical
