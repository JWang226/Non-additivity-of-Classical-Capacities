import CapacityGap.BellReadout

/-! Actual normalized input states and the decoding unitary for a displacement error basis. -/
noncomputable section
namespace Nonadditivity.BellColumns
open Finset Entropy Channels
open scoped Classical Matrix Kronecker ComplexOrder
variable {d G F : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F]
variable (W : G → Matrix d d ℂ)
    (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0)
    (e : (d×d) ≃ G)

def amplitude (a : G) := (Real.sqrt (1 / (Fintype.card d:ℝ)):ℂ) • Flagged.bellAmplitude (W a)
def projector (a : G) := Matrix.vecMulVec (amplitude W a) (star (amplitude W a))

/-- The normalized Bell input for displacement label a is a positive, trace-one matrix. -/
def input (a : G) : DensityMatrix (d×d) where
  matrix := projector W a
  positive := Matrix.posSemidef_vecMulVec_self_star _
  normalized := by
    let r : ℝ := Real.sqrt (1/(Fintype.card d:ℝ))
    have rr : r*r=1/(Fintype.card d:ℝ) := Real.mul_self_sqrt (by positivity)
    calc
      _ = ((r*r:ℝ):ℂ)*(∑ x,star (Flagged.bellAmplitude (W a) x)*Flagged.bellAmplitude (W a) x) := by
        rw [projector,Matrix.trace_vecMulVec,Finset.mul_sum]
        apply sum_congr rfl
        intro x _
        simp [amplitude,r,Pi.star_apply,mul_comm,mul_assoc,mul_left_comm]
      _ = _ := by rw [Flagged.bell_overlap,orth,if_pos rfl,rr]; simp [Fintype.card_ne_zero]

/-- The output index G represents the physical two-register basis through e.
Its Bell columns are labeled by the original displacement labels. -/
def decoder : unitary (Matrix G G ℂ) :=
  ⟨Matrix.of (fun x a => amplitude W a (e.symm x)),by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext a b : 1
    change (∑ x,star (amplitude W a (e.symm x))*amplitude W b (e.symm x))=_
    rw [e.symm.sum_comp (fun x => star (amplitude W a x)*amplitude W b x)]
    let r : ℝ := Real.sqrt (1 / (Fintype.card d : ℝ))
    have rr : r*r=1/(Fintype.card d:ℝ) := Real.mul_self_sqrt (by positivity)
    have term (x) : star (amplitude W a x)*amplitude W b x = ((r*r:ℝ):ℂ)*
        (star (Flagged.bellAmplitude (W a) x)*Flagged.bellAmplitude (W b) x) := by
      simp [amplitude,r,mul_left_comm,mul_comm,mul_assoc]
    simp_rw [term]
    rw [←Finset.mul_sum,Flagged.bell_overlap,orth,rr,Matrix.one_apply]
    split <;> simp [Fintype.card_ne_zero]⟩

end Nonadditivity.BellColumns
