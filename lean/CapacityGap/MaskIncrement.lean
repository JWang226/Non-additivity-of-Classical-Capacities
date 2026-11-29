import CapacityGap.Affinity
import CapacityGap.Collision
import CapacityGap.MaskIntersection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! Umegaki relative entropy of nested erasures is their actual difference
of von Neumann entropies. All logs are evaluated spectrally with log 0 = 0. -/
noncomputable section
namespace Nonadditivity.MaskIncrement
open Entropy Channels Affinity
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem log_cfc (b : DensityMatrix d) : logState b = cfc Real.log b.matrix := by
  rw [b.positive.isHermitian.cfc_eq]
  rfl

theorem entropy_of_erase {G : Type*} [Fintype G] [Nonempty G]
    (U : G → unitary (Matrix d d ℂ)) (a b : DensityMatrix d)
    (hb : (KrausChannel.uniformUnitary U).map a.matrix = b.matrix)
    (hf : ∀ y, Collision.translate U y b.matrix = b.matrix) :
    relativeEntropy a b = b.vonNeumann - a.vonNeumann := by
  have each (y : G) : (Collision.translate U y a.matrix * logState b).trace =
      (a.matrix * logState b).trace := by
    let V : Matrix d d ℂ := U y
    have unit : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
    have cb : Commute b.matrix V := by
      have hh := congrArg (· * V) (hf y)
      change V * b.matrix * Vᴴ * V = b.matrix * V at hh
      simp only [Matrix.mul_assoc, unit, Matrix.mul_one] at hh
      exact hh.symm
    have cm : Commute (logState b) V := (log_cfc b) ▸ cb.cfc_real Real.log
    change (V * a.matrix * Vᴴ * logState b).trace = _
    calc
      _ = (V * (a.matrix * (Vᴴ * logState b))).trace := by simp only [Matrix.mul_assoc]
      _ = (a.matrix * (Vᴴ * (logState b * V))).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [cm.eq, ← Matrix.mul_assoc (Vᴴ), unit, Matrix.one_mul]
  have htrace : (b.matrix * logState b).trace = (a.matrix * logState b).trace := by
    rw [← hb, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    change (∑ y, ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
      (Collision.translate U y a.matrix * logState b).trace) = _
    simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    simp [Fintype.card_ne_zero]
  rw [relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ← htrace, same_log, same_log]
  simp only [DensityMatrix.vonNeumann, shannon]
  ring

/-- The divergence of the two actual flagged-channel branches equals their
entropy increment, for every mask, coordinate, and input density. -/
theorem adjacent_entropy [Nonempty d] {p m : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    let s := fun (r : Bool) => (MaskAction.conditionalChannel (Function.update b i r) U).output ρ
    relativeEntropy (s true) (s false) = (s false).vonNeumann - (s true).vonNeumann := by
  let e (k : Fin m) := decide (k ≠ i)
  let u (y : Fin m → ZMod p) := U (MaskAction.erase e y)
  let s (r : Bool) := (MaskAction.conditionalChannel (Function.update b i r) U).output ρ
  have comp : (fun k => e k && Function.update b i true k) = Function.update b i false := by
    funext k
    by_cases h : k = i
    · subst k; simp [e]
    · simp [e,h,Function.update_of_ne]
  have hd := MaskIntersection.compose U W hcard horth hconj e (Function.update b i true) ρ
  rw [comp] at hd
  have hm : (KrausChannel.uniformUnitary u).map (s true).matrix = (s false).matrix :=
    congrArg DensityMatrix.matrix hd
  apply entropy_of_erase u _ _ hm
  intro y
  rw [← hm]
  apply Collision.conjugate_average u
  intro x z X
  change Collision.translate U _ (Collision.translate U _ _) = Collision.translate U _ _
  rw [Collision.translate_add U hmul]
  congr 1
  funext k
  cases h : e k <;> simp [MaskAction.erase,h]

end Nonadditivity.MaskIncrement
