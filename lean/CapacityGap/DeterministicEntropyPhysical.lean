import CapacityGap.DeterministicEntropyGeometry
import CapacityGap.PhysicalQueries
import CapacityGap.RecoveryFrame

/-! The Fourier record on a list of physical forms, with its own completion
and Schur commutation matrix in each local block. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Finset RandomForm PhysicalSprinkling BlockGeometry BlockCoordinates ColorGeometry LocalChart
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime] (A : Fin n → RecoveryFrame p m)
local notation "Mask" => Fin (n*m) → Bool

def localMask (b : Mask) (j : Fin n) := bits ((A j).C (sectionMask b j))
def coreMask (b : Mask) : Mask := join (localMask A b)
def color (b c : Mask) (j : Fin n) := RegularMasks.color (localMask A b j) (sectionMask c j)
abbrev idx (b c : Mask) (t : Fin 4) (j : Fin n) := coords (color A b c j) t

theorem core_at (b : Mask) (j : Fin n) (i : Fin m) :
    coreMask A b (finProdFinEquiv (j,i))=localMask A b j i := by
  simp [coreMask,join]

theorem core_eq (b c : Mask) :
    DualMask.retained (p:=p) (coreMask A b) = Geometry.coreSpace (idx A b c 0) := by
  rw [coreMask,BlockGeometry.retained]
  congr 1
  funext j
  exact ColorGeometry.retained_core (localMask A b j) (sectionMask c j)

theorem local_core (b c : Mask) (j : Fin n) :
    CoreCompletion.radical (Geometry.oneForm (fun i => (A i).J) j) (SchurProjection.coreSpan (idx A b c 0 j)) = ⊥ := by
  change CoreCompletion.radical (Geometry.oneForm (fun i => (A i).J) j) (SchurProjection.coreSpan (K:=ZMod p) (coords (RegularMasks.color (localMask A b j) (sectionMask c j)) 0))=⊥
  rw [ColorGeometry.span,ColorGeometry.core_positions,show sites (localMask A b j)=_ from sites_bits _]
  exact (A j).core_regular _

theorem completed (b c : Mask) :
    CoreCompletion.radical (Geometry.manyForm (n:=n) (fun i => (A i).J)) (Geometry.coreSpace (idx A b c 0))=⊥ :=
  Geometry.completed _ _ (local_core A b c)

theorem invertible (b c : Mask) (j : Fin n) :
    IsUnit ((ChartCore.matrix (A j).J).submatrix (idx A b c 0 j) (idx A b c 0 j)).det :=
  SchurProjection.minor_isUnit (A j).J _ (A j).two_ne_zero (local_core A b c j)

theorem disjoint (b c : Mask) (j : Fin n) (k t) : idx A b c 0 j k≠idx A b c 1 j t :=
  away _ (by decide : (0:Fin 4)≠1) _ _

/-- Every enlarged physical mask equals the completed core plus the retained tuple of words. -/
theorem enlarged (b c : Mask) :
    DualMask.retained (p:=p) (SprinkledMask.joinMask (coreMask A b) c) =
    CoreMaskTwirl.total (Geometry.manyForm (n:=n) (fun i => (A i).J)) (Geometry.coreSpace (idx A b c 0))
      (Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1)) := by
  let z (j : Fin n) := SprinkledMask.joinMask (localMask A b j) (sectionMask c j)
  have he : SprinkledMask.joinMask (coreMask A b) c = join z := by
    funext k
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    change (coreMask A b (finProdFinEquiv (j,i)) || c (finProdFinEquiv (j,i))) =
      z (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1 _
    rw [core_at,Equiv.symm_apply_apply]
    rfl
  rw [he]
  exact Geometry.retained (fun i => (A i).J) _ _ (invertible A b c) z (fun j => enlarged_positions _ _)

abbrev words (b c : Mask) := Geometry.words (fun i => (A i).J) (idx A b c 0) (idx A b c 1) (disjoint A b c) (invertible A b c)
abbrev query (b c : Mask) (j : Fin n) (i) := Geometry.query (fun i => (A i).J) (idx A b c 0) (invertible A b c) j (idx A b c 2 j i)

/-- The one-block query of the selected finite chart acts on its own word by exactly
the rectangle used in the list event, even on entangled many-block inputs. -/
theorem test (b c : Mask) (j : Fin n) (i) (x : ∀ j,Fin (SchurRectangle.positions (color A b c j) 1).card → ZMod p) :
    let B := Geometry.manyForm (n:=n) (fun i => (A i).J)
    let Y := SchurRectangle.scheme (ZMod p) (color A b c j)
    (B.restrict (B.orthogonal (Geometry.coreSpace (idx A b c 0)))) (query A b c j i) (words A b c x).val =
      (ListRecovery.correctedRectangle Y.row Y.col Y.disjoint Y.correction (A j).J).toLin' (x j) i := by
  dsimp only
  rw [ColorGeometry.corrected]
  exact Geometry.test (fun i => (A i).J) _ _ (disjoint A b c) (invertible A b c) j _ i x

theorem fresh (b c : Mask) (j : Fin n) (i) :
    query A b c j i ∉ Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1) :=
  Geometry.fresh (fun i => (A i).J) _ _ (invertible A b c) _ _ (away _ (by decide : (2:Fin 4)≠0) i) (away _ (by decide : (2:Fin 4)≠1) i)

section Word
open SchurRectangle
variable (b c : Fin (n*m) → Bool)

abbrev V (j : Fin n) := Fin (positions (color A b c j) 1).card → ZMod p
abbrev q (j : Fin n) := (positions (color A b c j) 2).card
abbrev W := Geometry.support (fun i => (A i).J) (idx A b c 0) (idx A b c 1)

def coordinate (j : Fin n) (w : W A b c) : V A b c j := (words A b c).symm w j

theorem separates (x y : W A b c) (h : ∀ j, coordinate A b c j x=coordinate A b c j y) : x=y :=
  (words A b c).symm.injective (funext h)

def parity (j : Fin n) (i : Fin (q A b c j)) : V A b c j →ₗ[ZMod p] ZMod p :=
  (LinearMap.proj i).comp ((schur (idx A b c 2 j) (idx A b c 1 j) (idx A b c 0 j) (A j).J).toLin')

theorem physical (j : Fin n) (i : Fin (q A b c j)) (w : W A b c) :
    let B := Geometry.manyForm (n:=n) (fun i => (A i).J)
    (B.restrict (B.orthogonal (Geometry.coreSpace (idx A b c 0)))) (query A b c j i) w.val =
      parity A b c j i (coordinate A b c j w) := by
  have h := test A b c j i ((words A b c).symm w)
  dsimp only at h
  rw [LinearEquiv.apply_symm_apply,ColorGeometry.corrected] at h
  exact h

end Word
open QIT Entropy Channels SprinkledMask FourierRecord
open scoped MatrixOrder ComplexOrder
structure Record (b c : Mask) where
  ret : Submodule (ZMod p) (Geometry.coreSpace (p := p) (idx A b c 0))
  coeff : W A b c → CMatrix ret
  unitMass : ∑ w, mass (Flagged.bellAmplitude (coeff w)) = 1
  effect : ∀ j, Fin (q A b c j) → ZMod p → CMatrix (ret × ret)

namespace Record
variable {A : Fin n → RecoveryFrame p m} {b c : Fin (n*m) → Bool} (R : Record A b c)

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

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
abbrev F := Geometry.manyForm (fun i => (A i).J)
theorem alternating : (F A).IsAlt :=
  Geometry.alt _ (fun i => ChartCore.matrix_isAlt (A i).J (A i).two_ne_zero)
theorem nonsingular : (F A).Nondegenerate :=
  Geometry.nondegenerate _ (fun i => ChartCore.matrix_isAlt (A i).J (A i).two_ne_zero)
    (fun i => (A i).regular_form)

variable (Y : CoreTensor.Representation (F A) d)
abbrev noise := DualMask.displacement (F A) (alternating A) (nonsingular A) Y
abbrev output (ρ : DensityMatrix d) (b : Mask) :=
  PhysicalRecord.masked (F A) (alternating A) (nonsingular A) Y b ρ
def residualRejection (z : DensityMatrix d) (P : CMatrix d) (k : ℝ) : ℝ :=
  1-(P*CFC.sqrt z.matrix*P*CFC.sqrt z.matrix).trace.re/k

set_option maxHeartbeats 1200000 in
/-- One witness gives the entropy, Holevo information, and Born errors for the same
Fourier coefficient distribution at the given masks. No recovery inequality is assumed. -/
theorem fourier_record (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card (Fin (n*m) → ZMod p)=Fintype.card d*Fintype.card d)
    (ρ : DensityMatrix d) (b c : Mask)
    (P : Fin (n*m) → CMatrix d) (k : ℝ) (hk : 0 < k)
    (tests : ∀ i, coreMask A b i=false → 0≤P i ∧ P i≤1 ∧
      (MaskAction.conditionalChannel (Function.update (coreMask A b) i true) (noise A Y)).map (P i)=P i ∧
      (MaskAction.conditionalChannel (coreMask A b) (noise A Y)).map (P i)≤k • 1) :
    let f := fun mask : Mask => Real.log (Fintype.card d)-(output A Y ρ mask).vonNeumann
    let base := coreMask A b
    let mask := joinMask base c
    let z := output A Y ρ mask
    ∃ R : Record A b c,
      f mask - f base ≤ shannon R.prob ∧
      R.information ≤ (sites base).card * Real.log p - 2*f base ∧
      (∀ j i y, 0 ≤ R.effect j i y ∧ R.effect j i y ≤ 1) ∧
      (∀ j i, ∑ y, R.effect j i y ≤ ((p:ℝ)*k) • 1) ∧
      (∀ j i, R.error j i = residualRejection z (P (rowIndex A b c j i)) k) ∧
      ∀ i, mask i=false →
        ((output A Y ρ (Function.update mask i true)).matrix * P i).trace =
        ((output A Y ρ (Function.update base i true)).matrix * P i).trace := by
  intro f base mask z
  let F := F A
  let S := Geometry.coreSpace (p:=p) (idx A b c 0)
  let U := W A b c
  obtain ⟨r, s, _, _, make⟩ := PhysicalQueries.common F (alternating A) (nonsingular A)
    h₂ Y hd base S (core_eq A b c) (completed A b c)
  obtain ⟨C, hμ, hgain, hmem, chooseTests⟩ := make ρ mask U (enlarged A b c)
  let I := Σ j, Fin (q A b c j)
  let v (e : I) := query A b c e.1 e.2
  let loc (e : I) := rowIndex A b c e.1 e.2
  have prop (e : I) := tests (loc e) (row_outside A b c e.1 e.2)
  have ln (e : I) : DualMask.retained (Function.update base (loc e) true) =
      CoreMaskTwirl.total F S (Submodule.span (ZMod p) {v e}) := by
    have hb : DualMask.retained (p:=p) base = CoreMaskTwirl.total F S ⊥ := by
      simpa [CoreMaskTwirl.total] using core_eq A b c
    simpa only [bot_sup_eq] using Geometry.block_update (fun i => (A i).J) (idx A b c 0) (invertible A b c) base ⊥ hb e.1 (idx A b c 2 e.1 e.2)
  have en (e : I) := Geometry.block_update (fun i => (A i).J) (idx A b c 0) (invertible A b c) mask U
    (enlarged A b c) e.1 (idx A b c 2 e.1 e.2)
  obtain ⟨E, effect, pack, hit⟩ := chooseTests I loc v (fun e => fresh A b c e.1 e.2)
    (fun e => P (loc e)) k hk (fun e => ⟨(prop e).1,(prop e).2.1⟩)
    (fun e => (prop e).2.2.2) (fun e => (prop e).2.2.1) ln en
  let R : Record A b c := ⟨r,C,hμ,fun j i => E ⟨j,i⟩⟩
  refine ⟨R, ?_, hmem, fun j i => effect ⟨j,i⟩, fun j i => pack ⟨j,i⟩, ?_, ?_⟩
  · change _ - _ - (_ - _) ≤ _
    change (output A Y ρ base).vonNeumann - (output A Y ρ mask).vonNeumann ≤ shannon R.prob at hgain
    linarith only [hgain]
  · intro j i
    have hh := (hit ⟨j,i⟩).2
    change k * (∑ w, R.prob w * ((R.density w).matrix * R.effect j i
      ((F.restrict (F.orthogonal S)) (v ⟨j,i⟩) w.val)).trace.re) =
      (P (loc ⟨j,i⟩)*CFC.sqrt z.matrix*P (loc ⟨j,i⟩)*CFC.sqrt z.matrix).trace.re at hh
    simp_rw [show ∀ w : U, (F.restrict (F.orthogonal S)) (v ⟨j,i⟩) w.val =
      parity A b c j i (coordinate A b c j w) from physical A b c j i] at hh
    rw [Record.error,residualRejection,←hh]
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,show ∑ w, R.prob w = 1 from R.unitMass]
    field_simp
  · intro i hi
    obtain ⟨j,i,rfl⟩ := index_of_outside A b c i hi
    exact (hit ⟨j,i⟩).1

end Nonadditivity.DeterministicEntropy.Physical
