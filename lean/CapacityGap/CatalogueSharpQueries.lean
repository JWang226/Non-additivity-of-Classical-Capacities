import CapacityGap.CatalogueSharpQuery
import CapacityGap.SMFiniteShiftPenalty

/-! The finite shift estimate on the eligible coordinates of an arbitrary
completion, with the actual original tests, output states, and Born readout. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Affinity Entropy PhysicalSprinkling SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

theorem shift_on_queries {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    (L : (Fin N → Bool) → Fin N → Mat d) (err : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) P.U).map (L b i)=L b i)
    (l t k : ℝ) (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hN : 0<N)
    (c₀ : ℝ) (hc₀ : 0<c₀) (mq : 0<average C l t (fun _ _ _ => 1)) :
    let mask := fun b c => joinMask (bits (C b)) c
    let D := fun b c i => relativeEntropy (state P ρ (Function.update (mask b c) i true)) (state P ρ (mask b c))
    let raw := fun b _ i => 1-((state P ρ (Function.update b i true)).matrix*L b i).trace.re
    let count := average C l t (fun _ _ _ => 1)
    (∀ b c i, mask b c i=false → (k/(p:ℝ))*(1-err b c i) =
      (L b i*CFC.sqrt (state P ρ (mask b c)).matrix*L b i*CFC.sqrt (state P ρ (mask b c)).matrix).trace.re) →
    Real.exp (-Real.log 2*(average C l t D / count / Real.log 2) -
      2*Real.log (1+c₀)*(average C l t raw/count)) - (1+2*c₀)/c₀^2 ≤
        (k/(p:ℝ))*(1-average C l t err/count) := by
  intro mask D raw count born
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let q (a : QueryLaw.Row C) := QueryLaw.weight C l t a / (count/N)
  have norm (f : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ) :
      ∑ a, q a*f a.1 a.2.1 a.2.2.val = average C l t f/count := by
    simp only [q,div_mul_eq_mul_div,←sum_div,QueryLaw.sum]
    field_simp [mq.ne',hN'.ne']
  have mass : ∑ a, q a=1 := by
    have h := norm (fun _ _ _ => 1)
    calc
      _ = count/count := by simpa only [mul_one] using h
      _ = 1 := div_self (show count≠0 from mq.ne')
  have old (b c i) : ((state P ρ (Function.update (mask b c) i true)).matrix*L b i).trace =
      ((state P ρ (Function.update b i true)).matrix*L b i).trace := by
    have subset (j : Fin N) (hj : Function.update b i true j = true) : Function.update (mask b c) i true j = true := by
      by_cases eq : j=i
      · subst j; simp
      · rw [Function.update_of_ne eq] at hj ⊢
        have member : j ∈ C b := inc b (by simp [sites,hj])
        simp only [mask,joinMask,bits, decide_eq_true member,Bool.true_or]
    have sup := SMFiniteShift.fixed_on_larger P _ _ subset (L b i) (tests b i).2.2
    exact (fixed_expectation P ρ _ _ sup).trans (fixed_expectation P ρ _ _ (tests b i).2.2).symm
  have point (a : QueryLaw.Row C) := by
    let i := a.2.2.val
    let b := a.1
    let c := a.2.1
    have bound := SMFiniteShift.effect_shift_penalty (state P ρ (Function.update (mask b c) i true))
      (state P ρ (mask b c)) (L b i) (MaskAffinity.adjacent_domination P.U _ _ _)
      (tests b i).1 (tests b i).2.1 c₀ hc₀
    rw [old,←born b c i a.2.2.property] at bound
    exact bound
  have main := sharp_query_jensen q (fun a => D a.1 a.2.1 a.2.2.val)
    (fun a => raw a.1 a.2.1 a.2.2.val) (fun a => err a.1 a.2.1 a.2.2.val)
    (a:=2*Real.log (1+c₀)) (q:=(1+2*c₀)/c₀^2)
    (κ:=k/(p:ℝ)) (fun a => div_nonneg (QueryLaw.weight_pos C hl ht a) (div_nonneg mq.le hN'.le)) mass (fun a => by
      convert point a using 3
      dsimp [D,raw]
      ring)
  rw [norm D,norm raw,norm err] at main
  rw [show -Real.log 2*(average C l t D/count/Real.log 2) = -(average C l t D/count) by field_simp]
  exact main

/-- Specializing the translated-test multiplier to the alphabet size gives the finite trial bound. -/
theorem sharp_shift_on_queries {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    (L : (Fin N → Bool) → Fin N → Mat d) (err : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) P.U).map (L b i)=L b i)
    (l t k : ℝ) (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hN : 0<N)
    (mq : 0<average C l t (fun _ _ _ => 1)) :
    let mask := fun b c => joinMask (bits (C b)) c
    let D := fun b c i => relativeEntropy (state P ρ (Function.update (mask b c) i true)) (state P ρ (mask b c))
    let raw := fun b _ i => 1-((state P ρ (Function.update b i true)).matrix*L b i).trace.re
    let count := average C l t (fun _ _ _ => 1)
    (∀ b c i, mask b c i=false → (k/(p:ℝ))*(1-err b c i) =
      (L b i*CFC.sqrt (state P ρ (mask b c)).matrix*L b i*CFC.sqrt (state P ρ (mask b c)).matrix).trace.re) →
    Real.exp (-Real.log 2*(average C l t D / count / Real.log 2) -
      2*Real.log (1+(p:ℝ))*(average C l t raw/count)) - (1+2*(p:ℝ))/(p:ℝ)^2 ≤
        (k/(p:ℝ))*(1-average C l t err/count) :=
  shift_on_queries P ρ C inc L err tests l t k hl ht hN (p:ℝ)
    (Nat.cast_pos.mpr (NeZero.pos p)) mq

end Nonadditivity.DeterministicEntropy.Physical
