import CapacityGap.SprinkledTrials

/-! The Fourier ensemble at a pair of physical masks, its entropy bounds and the
Born probabilities of independent residual Schur row queries. -/

noncomputable section
namespace Nonadditivity.SMPhysicalRows
open QIT Entropy Channels LocalChart PhysicalSprinkling SprinkledGeometry SprinkledMask
open SprinkledRecovery BlockSchur FourierRecord Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p m n : ℕ} [Fact p.Prime] (A : RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool
local notation "Mat" => CMatrix (Fin n → A.R)

structure Record (b c : Mask) where
  ret : Submodule (ZMod p) (coreSpace (p := p) (idx A b c 0))
  coeff : W A b c → CMatrix ret
  unitMass : ∑ w, mass (Flagged.bellAmplitude (coeff w)) = 1
  effect : ∀ j, Fin (q A b c j) → ZMod p → CMatrix (ret × ret)

namespace Record
variable {A : RecoveryFrame p m} {b c : Fin (n*m) → Bool} (R : Record A b c)

def prob (w : W A b c) := mass (Flagged.bellAmplitude (R.coeff w))
theorem prob_nonneg (w : W A b c) : 0 ≤ R.prob w := mass_nonneg _
def density (w : W A b c) := ket (Flagged.bellAmplitude (R.coeff w))
def information := (DensityMatrix.mixture R.prob R.prob_nonneg R.unitMass R.density).vonNeumann -
    ∑ w, R.prob w * (R.density w).vonNeumann

def error (j : Fin n) (i : Fin (q A b c j)) := ∑ w, R.prob w *
  (1 - ((R.density w).matrix * R.effect j i (parity A b c j i (coordinate A b c j w))).trace.re)

end Record

abbrev rowIndex (b c : Mask) (j : Fin n) (i : Fin (q A b c j)) :=
  finProdFinEquiv (j,idx A b c 2 j i)

theorem row_outside (b c : Mask) (j : Fin n) (i : Fin (q A b c j)) :
    coreMask A b (rowIndex A b c j i) = false := by
  have h := ColorGeometry.color_at (color A b c j) 2 i
  change (if localMask A b j (idx A b c 2 j i) then 0 else if LocalChart.sectionMask c j (idx A b c 2 j i) then 1 else 2:Fin 4)=2 at h
  rw [rowIndex,core_at]
  cases e : localMask A b j (idx A b c 2 j i) <;> simp_all

theorem index_of_outside (b c : Mask) (k : Fin (n*m)) (h : joinMask (coreMask A b) c k=false) :
    ∃ j : Fin n, ∃ i : Fin (q A b c j), rowIndex A b c j i = k := by
  obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective k
  have he : color A b c j l=2 := by
    simp only [joinMask,core_at] at h
    cases h₁ : localMask A b j l <;> cases h₂ : c (finProdFinEquiv (j,l)) <;>
      simp_all [color,RegularMasks.color,LocalChart.sectionMask]
  have hr : l ∈ Set.range (idx A b c 2 j) := by
    rw [show Set.range (idx A b c 2 j) = (SchurRectangle.positions (color A b c j) 2 : Set (Fin m)) from ColorGeometry.range_coords _ _]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  obtain ⟨i,hi⟩ := hr
  exact ⟨j,i,by rw [rowIndex,hi]⟩

set_option maxHeartbeats 1200000 in
/-- One witness gives the entropy, Holevo information, and Born errors for the same
Fourier coefficient distribution at the given masks. No recovery inequality is assumed. -/
theorem fourier_record (ρ : DensityMatrix (Fin n → A.R)) (b c : Mask)
    (P : Fin (n*m) → Mat) (k : ℝ) (hk : 0 < k)
    (tests : ∀ i, coreMask A b i=false → 0≤P i ∧ P i≤1 ∧
      (MaskAction.conditionalChannel (Function.update (coreMask A b) i true) (A.system n).U).map (P i)=P i ∧
      (MaskAction.conditionalChannel (coreMask A b) (A.system n).U).map (P i)≤k • 1) :
    let f := deficit (A.system n) ρ
    let base := coreMask A b
    let mask := joinMask base c
    let z := state (A.system n) ρ mask
    ∃ R : Record A b c,
      f mask - f base ≤ shannon R.prob ∧
      R.information ≤ (sites base).card * Real.log p - 2*f base ∧
      (∀ j i y, 0 ≤ R.effect j i y ∧ R.effect j i y ≤ 1) ∧
      (∀ j i, ∑ y, R.effect j i y ≤ ((p:ℝ)*k) • 1) ∧
      (∀ j i, R.error j i = SprinkledTrials.rejection A z (P (rowIndex A b c j i)) k) ∧
      ∀ i, mask i=false →
        ((state (A.system n) ρ (Function.update mask i true)).matrix * P i).trace =
        ((state (A.system n) ρ (Function.update base i true)).matrix * P i).trace := by
  intro f base mask z
  let F := manyForm (n:=n) A.J
  let S := coreSpace (p:=p) (idx A b c 0)
  let U := W A b c
  let ha := BlockCoordinates.alt n _ (ChartCore.matrix_isAlt A.J A.two_ne_zero)
  let hn := BlockCoordinates.nondegenerate n _ (ChartCore.matrix_isAlt A.J A.two_ne_zero) A.regular_form
  let Y := BlockCoordinates.representation n _ A.physical
  obtain ⟨r, s, _, _, make⟩ := PhysicalQueries.common F ha hn A.two_ne_zero Y
    (BlockCoordinates.cardinality n A.cardinality) base S (core_eq A b c) (completed A b c)
  obtain ⟨C, hμ, hgain, hmem, chooseTests⟩ := make ρ mask U (enlarged A b c)
  let I := Σ j, Fin (q A b c j)
  let v (e : I) := query A b c e.1 e.2
  let loc (e : I) := rowIndex A b c e.1 e.2
  have prop (e : I) := tests (loc e) (row_outside A b c e.1 e.2)
  have ln (e : I) : DualMask.retained (Function.update base (loc e) true) =
      CoreMaskTwirl.total F S (Submodule.span (ZMod p) {v e}) := by
    have hb : DualMask.retained (p:=p) base = CoreMaskTwirl.total F S ⊥ := by
      simpa [CoreMaskTwirl.total] using core_eq A b c
    simpa only [bot_sup_eq] using QueryMasks.block_update A.J (idx A b c 0) (invertible A b c) base ⊥ hb e.1 (idx A b c 2 e.1 e.2)
  have en (e : I) := QueryMasks.block_update A.J (idx A b c 0) (invertible A b c) mask U
    (enlarged A b c) e.1 (idx A b c 2 e.1 e.2)
  obtain ⟨E, effect, pack, hit⟩ := chooseTests I loc v (fun e => fresh A b c e.1 e.2)
    (fun e => P (loc e)) k hk (fun e => ⟨(prop e).1,(prop e).2.1⟩)
    (fun e => (prop e).2.2.2) (fun e => (prop e).2.2.1) ln en
  let R : Record A b c := ⟨r,C,hμ,fun j i => E ⟨j,i⟩⟩
  refine ⟨R, ?_, hmem, fun j i => effect ⟨j,i⟩, fun j i => pack ⟨j,i⟩, ?_, ?_⟩
  · change _ - _ - (_ - _) ≤ _
    change (state (A.system n) ρ base).vonNeumann - (state (A.system n) ρ mask).vonNeumann ≤ shannon R.prob at hgain
    linarith only [hgain]
  · intro j i
    have hh := (hit ⟨j,i⟩).2
    change k * (∑ w, R.prob w * ((R.density w).matrix * R.effect j i
      ((F.restrict (F.orthogonal S)) (v ⟨j,i⟩) w.val)).trace.re) =
      (P (loc ⟨j,i⟩)*CFC.sqrt z.matrix*P (loc ⟨j,i⟩)*CFC.sqrt z.matrix).trace.re at hh
    simp_rw [show ∀ w : U, (F.restrict (F.orthogonal S)) (v ⟨j,i⟩) w.val =
      parity A b c j i (coordinate A b c j w) from physical A b c j i] at hh
    rw [Record.error,SprinkledTrials.rejection,←hh]
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,show ∑ w, R.prob w = 1 from R.unitMass]
    field_simp
  · intro i hi
    obtain ⟨j,i,rfl⟩ := index_of_outside A b c i hi
    exact (hit ⟨j,i⟩).1

end Nonadditivity.SMPhysicalRows
