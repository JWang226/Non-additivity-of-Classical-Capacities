import CapacityGap.SMFiniteTiltPolynomial
import CapacityGap.SMFiniteTiltLaw
import CapacityGap.SMFiniteTiltBoundary

/-! Sharp fixed-mask collision gain from the displacement correlations themselves. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Collision Finset Channels
open scoped Matrix MatrixOrder ComplexOrder

/-- The physical collision gain for any finite projective displacement system in a
diagonal basis for the fully twirled state. The state may have zero eigenvalues. -/
theorem diagonal_core_gain {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ))
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ)*(U z : Matrix d d ℂ) = c • (U (y+z) : Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (b : d → ℝ) (hb : ∀ i, 0 ≤ b i)
    (mass : ∑ i, b i = 1)
    (href : (KrausChannel.uniformUnitary U).map ρ = Matrix.diagonal (fun i => (b i : ℂ)))
    (D K η : ℝ) (hD : 0 < D) (hK : 0 < K) (hη : 0 < η) (hη' : η < 1) :
    (Real.log D + ∑ i, b i*Real.log (b i))/Real.log 2 +
      ∑ j, gain p η K⁻¹ (relativeSquare b ((MaskAction.conditionalChannel
        (fun i => decide (i ∈ ({j} : Finset (Fin m)))) U).map ρ)) ≤
      Real.logb 2 (∑ t, Tilt.maskMass η t *
        (K⁻¹^(trueSites t).card * (D * maskScore U ρ (trueSites t)))) := by
  classical
  let q := (Fintype.card (Fin m → ZMod p) : ℝ)⁻¹
  let R (y : Fin m → ZMod p) := translate U y ρ
  let w := phaseWeight (m:=m) p η K
  let Z := Matrix.diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ))
  let μ (y : Fin m → ZMod p) := q*(ρ*Z*R y*Z).trace.re
  let G (j : Fin m) := relativeSquare b ((MaskAction.conditionalChannel
    (fun i => decide (i ∈ ({j} : Finset (Fin m)))) U).map ρ)
  let A := ∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card * maskScore U ρ (trueSites t))
  have avg (i j : d) : (q:ℂ) * ∑ y, R y i j = Matrix.diagonal (fun i => (b i:ℂ)) i j := by
    simpa only [q,R,Complex.ofReal_inv,Complex.ofReal_natCast] using average_entry U ρ b href i j
  have geom := spectral_mass U (Collision.translate_add U hmul) ρ b href
  have normal := orbit_polynomial_zero ρ R q b hb mass avg geom
  have der := orbit_polynomial_derivative ρ R q b hb w avg geom
  change (∑ a, orbitCoeff ρ R q b a * (orbitExponent w b a : ℂ)).re =
    (∑ y, μ y * Real.log (w y)) + ∑ i, b i*Real.log (b i) at der
  have marg := collision_marginals U hmul ρ b hb mass href
  change (∑ y, μ y) = 1 ∧ ∀ j, (∑ y, if y j = 0 then μ y else 0) = G j/p at marg
  have mean := log_weight_mean μ G hK hη.le hη' marg.1 marg.2
  change (∑ y, μ y * Real.log (w y)) = Real.log 2 * ∑ j, gain p η K⁻¹ (G j) at mean
  have edges := trace_boundary U hmul ρ hρ b hb mass href K η hK hη hη'
  have hA : 0 < A := phase_budget_pos U ρ hρ b mass href K η hK hη hη'
  have bounded := log_gain_of_boundary (orbitCoeff ρ R q b) (orbitExponent w b) normal hA
    (fun z hz => by rw [orbit_polynomial_value]; exact edges.1 z hz)
    (fun z hz => by rw [orbit_polynomial_value]; exact edges.2 z hz)
  rw [der,mean] at bounded
  have factor : (∑ t, Tilt.maskMass η t * (K⁻¹^(trueSites t).card *
      (D * maskScore U ρ (trueSites t)))) = D*A := by
    dsimp only [A]
    rw [Finset.mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [factor,Real.logb,Real.log_mul hD.ne' hA.ne']
  change (Real.log D + ∑ i, b i*Real.log (b i))/Real.log 2 +
    ∑ j, gain p η K⁻¹ (G j) ≤ _
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (mul_le_mul_iff_of_pos_right log2).mp
  rw [add_mul,div_mul_cancel₀ _ log2.ne',div_mul_cancel₀ _ log2.ne']
  linarith only [bounded,mul_comm (∑ j, gain p η K⁻¹ (G j)) (Real.log 2)]
end Nonadditivity.SMFiniteTilt
