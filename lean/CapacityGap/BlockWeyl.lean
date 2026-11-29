import CapacityGap.CoreTensor
import CapacityGap.Moment

/-! The fixed physical Weyl chart on every direct sum of displacement spaces. -/
noncomputable section
namespace Nonadditivity.BlockWeyl
open Finset CoreTensor
open scoped Classical Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def form (n : ℕ) (B : LinearMap.BilinForm K V) : LinearMap.BilinForm K (Fin n → V) :=
  ∑ i, B.compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

theorem form_apply (n : ℕ) (B : LinearMap.BilinForm K V) (v w : Fin n → V) :
    form n B v w = ∑ i, B (v i) (w i) := by
  simp [form,LinearMap.sum_apply]

theorem alt (n : ℕ) (B : LinearMap.BilinForm K V) (ha : B.IsAlt) : (form n B).IsAlt := by
  intro v
  rw [form_apply]
  exact Finset.sum_eq_zero (fun i _ => ha (v i))

theorem nondegenerate (n : ℕ) (B : LinearMap.BilinForm K V) (ha : B.IsAlt) (hn : B.Nondegenerate) :
    (form n B).Nondegenerate := by
  apply (alt n B ha).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  funext i
  apply hn.1
  intro y
  have h := hx (Pi.single i y)
  simpa [form_apply,Pi.single_apply,apply_ite] using h

variable {p : ℕ} [Fact p.Prime] {E d : Type*} [AddCommGroup E] [Module (ZMod p) E]
  [DecidableEq E] [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
theorem tensor_mul {n : ℕ} (A C : Fin n → Matrix d d ℂ) :
    Moment.blockTensor A * Moment.blockTensor C = Moment.blockTensor (fun i => A i*C i) := by
  ext a b
  simp only [Moment.blockTensor,Matrix.mul_apply,Matrix.of_apply,Fintype.prod_sum,←Finset.prod_mul_distrib]

/-- The full block realization uses the same one-block matrices at every length. -/
def representation (n : ℕ) (B : LinearMap.BilinForm (ZMod p) E) (X : Representation B d) :
    Representation (form n B) (Fin n → d) := by
  let W (v : Fin n → E) := Moment.blockTensor (fun i => X.W (v i))
  refine ⟨W,?_,?_,?_,?_⟩
  · ext a b
    by_cases h : a=b
    · simp [W,Moment.blockTensor,X.zero,h,Matrix.one_apply]
    · obtain ⟨i,hi⟩ : ∃ i, a i≠b i := by simpa [funext_iff] using h
      simp only [W,Moment.blockTensor,Matrix.of_apply,Pi.zero_apply,X.zero,Matrix.one_apply,if_neg h]
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  · intro v w
    rw [show W v*W w=Moment.blockTensor (fun i => X.W (v i)*X.W (w i)) from tensor_mul ..]
    ext a b
    simp only [W,Moment.blockTensor,Matrix.of_apply,X.mul,Matrix.smul_apply,smul_eq_mul,
      Finset.prod_mul_distrib,form_apply,Pi.add_apply]
    congr 1
    rw [Finset.sum_div]
    let a (i : Fin n) := B (v i) (w i) / 2
    have hsum (s : Finset (Fin n)) : (∏ i ∈ s, ZMod.stdAddChar (a i)) = ZMod.stdAddChar (∑ i ∈ s, a i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [hi,ih,AddChar.map_add_eq_mul]
    exact hsum univ
  · intro v
    ext a b
    simp [W,Moment.blockTensor,Matrix.conjTranspose_apply,X.adjoint]
  · intro v
    have tr : (W v).trace=∏ i, (X.W (v i)).trace := by
      simp only [W,Moment.blockTensor,Matrix.trace,Matrix.diag,Matrix.of_apply,Fintype.prod_sum]
    rw [tr]
    simp_rw [X.trace]
    by_cases h : v=0
    · simp [h]
    · obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by simpa [funext_iff] using h
      rw [if_neg h]
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)

omit [AddCommGroup E] [DecidableEq E] [DecidableEq d] in
theorem cardinality [Fintype E] (n : ℕ) (h : Fintype.card E=Fintype.card d*Fintype.card d) :
    Fintype.card (Fin n → E) = Fintype.card (Fin n → d)*Fintype.card (Fin n → d) := by
  simp [h,mul_pow]

end Nonadditivity.BlockWeyl
