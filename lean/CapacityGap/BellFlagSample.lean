import CapacityGap.BellTensor
import CapacityGap.SubsetCapacity
import CapacityGap.BellDraw
import CapacityGap.BellColumns

/-! The conditional output blocks of the actual mask/list tensor channel on normalized Bell signals. -/
noncomputable section
namespace Nonadditivity.BellFlagSample
open Finset Channels Entropy BellColumns SubsetCapacity BellTensor
open scoped Classical Matrix Kronecker
variable {p h m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "L" => Fin m → Flag p h
local notation "R" => Fin m → Fin h

private theorem filter_draw (b : M) (s : L) (f : M → G → L → R → ℂ) :
    (∑ k : (Fin m → Bool×ZMod p) × ((Fin m → Flag p h) × (Fin m → Fin h)),
      if ((Prod.fst ∘ k.1),k.2.1)=(b,s) then f (Prod.fst ∘ k.1) (Prod.snd ∘ k.1) k.2.1 k.2.2 else 0) =
      ∑ y,∑ r,f b y s r := by
  let E := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => ZMod p)
  rw [Fintype.sum_prod_type]
  rw [←E.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ b',∑ y,∑ s',∑ r,if (b',s')=(b,s) then f b' y s' r else 0)=_
  rw [sum_eq_single b]
  · apply sum_congr rfl
    intro y _
    rw [sum_eq_single s]
    · simp
    · intro t _ ht; simp [ht]
    · simp
  · intro t _ ht; simp [ht]
  · simp

def regrouped (l : ℝ) (hl : 0≤l) (hl' : l≤1) (hh : 0<h) (hhp : h≤p)
    (U : G → unitary (Matrix d d ℂ)) :=
  ((Flagged.maskChannel l hl hl' U).tensor (partner hh hhp U)).reindex
    (Equiv.refl _) (Equiv.prodProdProdComm M d L d)

theorem entry (l : ℝ) (hl : 0≤l) (hl' : l≤1) (hh : 0<h) (hhp : h≤p)
    (U : G → unitary (Matrix d d ℂ)) (X : Matrix (d×d) (d×d) ℂ)
    (b b' : M) (s s' : L) (i j : d×d) :
    ((regrouped l hl hl' hh hhp U).map X) ((b,s),i) ((b',s'),j) =
      if (b,s)=(b',s') then (BellReadout.maskMass l b * prob L s : ℝ) *
        ∑ y : G,∑ r : R, (((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹:ℝ) *
        ((BellTensor.tensorUnitary (U (MaskAction.erase b y)) (BellOutput.conjugateUnitary (U (word s r))) : Matrix (d×d) (d×d) ℂ) * X *
          (BellTensor.tensorUnitary (U (MaskAction.erase b y)) (BellOutput.conjugateUnitary (U (word s r))) : Matrix (d×d) (d×d) ℂ)ᴴ) i j else 0 := by
  letI := nonempty_flags hhp
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  unfold regrouped Flagged.maskChannel Flagged.independentChannel partner pairChannel
  rw [joint_map,Flagged.channel_entry]
  split_ifs with hf
  · let f (b : M) (y : G) (s : L) (r : R) : ℂ :=
      ((∏ t,((if b t then l else 1-l)/(p:ℝ))) * prob (L×R) (s,r):ℝ) *
        ((BellTensor.tensorUnitary (U (MaskAction.erase b y)) (BellOutput.conjugateUnitary (U (word s r))) : Matrix (d×d) (d×d) ℂ) * X *
          (BellTensor.tensorUnitary (U (MaskAction.erase b y)) (BellOutput.conjugateUnitary (U (word s r))) : Matrix (d×d) (d×d) ℂ)ᴴ) i j
    change (∑ k : (Fin m → Bool×ZMod p) × ((Fin m → Flag p h) × (Fin m → Fin h)),
      if ((Prod.fst ∘ k.1),k.2.1)=(b,s) then f (Prod.fst ∘ k.1) (Prod.snd ∘ k.1) k.2.1 k.2.2 else 0)=_
    rw [filter_draw,Finset.mul_sum]
    apply sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro r _
    dsimp only [f]
    rw [←mul_assoc]
    congr 1
    push_cast
    simp [BellReadout.maskMass,prob,Fintype.card_prod,Finset.prod_mul_distrib,div_eq_mul_inv]
    ring
  · rfl

end Nonadditivity.BellFlagSample
