import CapacityGap.ChartPresentation

/-! Weyl multiplication, adjoints and orthogonality on the finite basis used by both physical channels. -/
noncomputable section
namespace Nonadditivity.BellChartLaws
open LocalChart ChartPresentation
open scoped Classical Matrix
variable {p g : ℕ} [Fact p.Prime] (A : Chart p g)
local notation "m" => (2*g^2 : ℕ)
local notation "D" => Fin (p^(m/2))
local notation "G" => (Fin m → ZMod p)
local notation "W" => (fun a : G => (unitaries A a : Matrix D D ℂ))

/-- Bell projectors fill the entire two-copy Hilbert basis. -/
def index (_A : Chart p g) : (D×D) ≃ G := Fintype.equivOfCardEq (by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card,←pow_add]
  congr 1
  omega)

/-- The selected representation, including its exact phase convention for taking adjoints. -/
theorem laws : ∃ phase : G → G → ℂ,
    (∀ y z, W y*W z=phase y z • W (y+z)) ∧
    (∀ y z, Complex.normSq (phase y z)=1) ∧
    (∀ a, (W a)ᴴ=W (-a)) ∧
    (∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card D:ℂ) else 0) := by
  obtain ⟨_,ht,hm⟩ := ChartPresentation.projective A
  choose phase hphase hmul using hm
  have adj (a : G) : (W a)ᴴ=W (-a) := by
    let F := (ChartCore.matrix A.J).toBilin'
    let e := DualMask.dual F A.regular_form
    let b := ChartPresentation.basis A
    change (Matrix.reindex b b (A.physical.W (-e a)))ᴴ = Matrix.reindex b b (A.physical.W (-e (-a)))
    simp only [map_neg, neg_neg, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, A.physical.adjoint, Matrix.conjTranspose_conjTranspose]
  refine ⟨phase,hmul,hphase,adj,?_⟩
  intro a b
  by_cases e : a=b
  · subst b
    have h : (W a)ᴴ*W a=1 := Unitary.coe_star_mul_self (ChartPresentation.unitaries A a)
    simp [h]
  · rw [if_neg e, adj, hmul, Matrix.trace_smul, ht _ (by exact fun h => e (neg_add_eq_zero.mp h))]
    simp

end Nonadditivity.BellChartLaws
