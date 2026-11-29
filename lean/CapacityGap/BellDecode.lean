import CapacityGap.BellColumns
import CapacityGap.BellTensor

/-! Diagonalization of every physical flagged Bell output in one fixed unitary basis. -/
noncomputable section
namespace Nonadditivity.BellDecode
open Finset Entropy Channels BellColumns
open scoped Classical Matrix Kronecker
variable {d G F : Type*} [Fintype d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F] (W : G → Matrix d d ℂ)
  (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0) (e : (d×d) ≃ G)

def basis := BellTensor.tensorUnitary (1:unitary (Matrix F F ℂ)) (decoder W orth e)

theorem entry (w : F×G → ℝ) (s t : F) (x y : G) :
    ((basis (F:=F) W orth e : Matrix (F×G) (F×G) ℂ)*Matrix.diagonal (fun z => (w z:ℂ))*
      (star (basis (F:=F) W orth e) : Matrix (F×G) (F×G) ℂ)) (s,x) (t,y) =
      if s=t then ∑ u, (w (s,u):ℂ)*projector W u (e.symm x) (e.symm y) else 0 := by
  rw [←BellReadout.projector_mixture]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,Matrix.vecMulVec,Pi.star_apply,
    basis,BellTensor.tensorUnitary,show ((1:unitary (Matrix F F ℂ)):Matrix F F ℂ)=1 from rfl,Matrix.kronecker_apply,Matrix.one_apply,decoder,Matrix.of_apply]
  by_cases eq : s=t
  · subst t
    rw [if_pos rfl,sum_eq_single s]
    · simp [projector,Matrix.vecMulVec]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · rw [if_neg eq]
    apply sum_eq_zero
    intro k _
    by_cases h : s=k
    · subst k; simp [Ne.symm eq]
    · simp [h]

end Nonadditivity.BellDecode
