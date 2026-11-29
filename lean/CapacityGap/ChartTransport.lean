import CapacityGap.ChartFourier
import Nonadditivity.Entropy
import Mathlib.LinearAlgebra.Trace

/-! Positivity, normalization and entropy under a physical matrix chart. -/
noncomputable section
namespace Nonadditivity.ChartTransport
open Entropy
open scoped Matrix Classical MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
variable (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix e e ℂ)

omit [DecidableEq e] in
theorem positive {a : Matrix d d ℂ} (h : a.PosSemidef) : (g a).PosSemidef := by
  obtain ⟨z,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [map_mul,map_star]
  exact Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg (g z))

omit [DecidableEq e] in
theorem order {a b : Matrix d d ℂ} (h : a ≤ b) : g a ≤ g b := by
  have z := positive g (Matrix.le_iff.mp h)
  rwa [map_sub,←Matrix.le_iff] at z

theorem trace (a : Matrix d d ℂ) : (g a).trace=a.trace := Matrix.trace_map g.toAlgEquiv a

include g in
theorem size : Fintype.card e=Fintype.card d := by
  have h := trace g (1:Matrix d d ℂ)
  rw [map_one,Matrix.trace_one,Matrix.trace_one] at h
  exact_mod_cast h

def state (a : DensityMatrix d) : DensityMatrix e :=
  ⟨g a.matrix,positive g a.positive,(trace g _).trans a.normalized⟩

theorem map_cfc (f : ℝ → ℝ) (a : Matrix d d ℂ) (ha : a.IsHermitian) :
    g (cfc f a) = cfc f (g a) := by
  refine StarAlgHomClass.map_cfc (S:=ℂ) g f a ?_ ?_ ?_ ?_
  · rw [ha.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  · exact g.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  · exact ha.isSelfAdjoint
  · exact ha.isSelfAdjoint.map g

private theorem entropy_trace (a : DensityMatrix d) :
    a.vonNeumann = -(cfc (fun x : ℝ => x*Real.log x) a.matrix).trace.re := by
  rw [Matrix.IsHermitian.cfc_eq (𝕜:=ℂ) a.positive.isHermitian]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
  simp [DensityMatrix.vonNeumann,shannon,DensityMatrix.weights]

/-- All entropies use the original density-matrix normalization and natural logarithm. -/
theorem entropy (a : DensityMatrix d) : (state g a).vonNeumann = a.vonNeumann := by
  rw [entropy_trace,entropy_trace]
  change -(cfc _ (g a.matrix)).trace.re=_
  rw [←map_cfc g _ _ a.positive.isHermitian,trace]

end Nonadditivity.ChartTransport
