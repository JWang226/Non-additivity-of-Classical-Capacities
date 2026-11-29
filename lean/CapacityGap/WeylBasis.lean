import CapacityGap.AlternatingMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Matrix.Hermitian

/-! Trace orthogonality and spanning of the physical Weyl matrices. -/
noncomputable section
namespace Nonadditivity.WeylBasis
open Finset
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {V d : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d]

variable (B : LinearMap.BilinForm (ZMod p) V) (W : V → Matrix d d ℂ)
    (ha : B.IsAlt)
    (hm : ∀ v w, W v * W w = ZMod.stdAddChar (B v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v)=(W v)ᴴ)
    (htr : ∀ v, (W v).trace = if v=0 then (Fintype.card d : ℂ) else 0)

include ha hm hadj in
omit [Fintype V] [DecidableEq V] [Nonempty d] in
/-- Multiplication by the opposite displacement is the inverse. -/
theorem unitary (hz : W 0 = 1) (v : V) : W v ∈ _root_.unitary (Matrix d d ℂ) := by
  apply Unitary.mem_iff.mpr
  change (W v)ᴴ * W v = 1 ∧ W v * (W v)ᴴ=1
  rw [← hadj,hm,hm]
  simp [ha v,hz]

include ha hm hadj htr in
omit [Fintype V] [DecidableEq d] [Nonempty d] in
/-- Trace inner products vanish off the equal displacement pair. -/
theorem orthogonal (v w : V) : ((W v)ᴴ * W w).trace =
    if w=v then (Fintype.card d:ℂ) else 0 := by
  rw [←hadj,hm,Matrix.trace_smul,htr]
  by_cases h : w=v
  · simp [h,ha v]
  · have hn : -v+w ≠ 0 := fun e => h (neg_add_eq_zero.mp e).symm
    simp [h,hn]

include ha hm hadj htr in
/-- Orthogonality proves independence, with no rank assumption beyond a nonempty register. -/
theorem independent : LinearIndependent ℂ W := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc v
  have h := congrArg (fun M : Matrix d d ℂ => ((W v)ᴴ * M).trace) hc
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,orthogonal B W ha hm hadj htr,Matrix.trace_zero,mul_ite,mul_zero] at h
  simpa using h

include ha hm hadj htr in
/-- A physical realization with |V|=d² is a basis of the entire matrix algebra. -/
theorem spans (hdim : Fintype.card V=Fintype.card d*Fintype.card d) :
    Submodule.span ℂ (Set.range W)=⊤ := by
  apply (independent B W ha hm hadj htr).span_eq_top_of_card_eq_finrank
  simpa [Module.finrank_matrix] using hdim

end Nonadditivity.WeylBasis
