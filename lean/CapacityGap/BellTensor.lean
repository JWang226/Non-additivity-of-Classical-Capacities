import CapacityGap.TensorFlags
import CapacityGap.BellReadout

/-! The tensor product of the two actual flagged Kraus channels after regrouping its output. -/
noncomputable section
namespace Nonadditivity.BellTensor
open Finset Channels
open scoped Classical Matrix Kronecker

variable {d e F S K H : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S] [Fintype K] [Fintype H]

def tensorUnitary (U : unitary (Matrix d d ℂ)) (V : unitary (Matrix e e ℂ)) : unitary (Matrix (d×e) (d×e) ℂ) :=
  ⟨(U : Matrix d d ℂ) ⊗ₖ (V : Matrix e e ℂ),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul]
    change ((star U : Matrix d d ℂ)*(U : Matrix d d ℂ)) ⊗ₖ ((star V : Matrix e e ℂ)*(V : Matrix e e ℂ))=1
    rw [Unitary.coe_star_mul_self,Unitary.coe_star_mul_self,Matrix.one_kronecker_one]⟩

theorem joint_map (w : K → ℝ) (hw : ∀ k,0≤w k) (nw : ∑ k,w k=1)
    (v : H → ℝ) (hv : ∀ k,0≤v k) (nv : ∑ k,v k=1) (U : K → unitary (Matrix d d ℂ)) (V : H → unitary (Matrix e e ℂ))
    (f : K → F) (s : H → S) (X : Matrix (d×e) (d×e) ℂ) :
    let C := ((Flagged.channel w hw nw U f).tensor (Flagged.channel v hv nv V s)).reindex
      (Equiv.refl _) (Equiv.prodProdProdComm F d S e)
    let A := Flagged.channel (fun x : K×H => w x.1*v x.2) (fun x => mul_nonneg (hw _) (hv _))
      (by simp [Fintype.sum_prod_type,←Finset.mul_sum,nw,nv])
      (fun x => tensorUnitary (U x.1) (V x.2)) (fun x => (f x.1,s x.2))
    C.map X=A.map X := by
  intro C A
  apply (KrausChannel.map_eq_of_kraus_equiv C A (Equiv.refl _) _ X).symm
  intro x
  ext ⟨⟨a,b⟩,⟨i,j⟩⟩ ⟨k,l⟩ : 1
  change (Flagged.channel _ _ _ _ _).kraus x ((a,b),(i,j)) (k,l) =
      (Flagged.channel w hw nw U f).kraus x.1 (a,i) k * (Flagged.channel v hv nv V s).kraus x.2 (b,j) l
  rw [TensorFlags.flagged_kraus,TensorFlags.flagged_kraus,TensorFlags.flagged_kraus]
  simp only [Prod.mk.injEq,tensorUnitary,Matrix.kronecker_apply,Real.sqrt_mul (hw _),Complex.ofReal_mul]
  by_cases h1 : f x.1=a <;> by_cases h2 : s x.2=b <;> simp [h1,h2]
  ring

end Nonadditivity.BellTensor
