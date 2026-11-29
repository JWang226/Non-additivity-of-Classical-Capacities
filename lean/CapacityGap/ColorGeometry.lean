import CapacityGap.BlockSchur
import CapacityGap.RegularMasks

/-! The core, Fourier words and fresh queries use exactly the coordinates of the list-recovery event. -/
noncomputable section
namespace Nonadditivity.ColorGeometry
open Finset RandomForm SchurProjection SchurRectangle PhysicalSprinkling RegularMasks
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]

def coords (a : Fin m → Fin 4) (c : Fin 4) : Fin (positions a c).card ↪ Fin m :=
  ((positions a c).orderEmbOfFin rfl).toEmbedding

theorem range_coords (a : Fin m → Fin 4) (c : Fin 4) : Set.range (coords a c) = (positions a c : Set (Fin m)) :=
  (positions a c).range_orderEmbOfFin rfl

theorem color_at (a : Fin m → Fin 4) (c : Fin 4) (i) : a (coords a c i)=c :=
  (mem_filter.mp ((positions a c).orderEmbOfFin_mem rfl i)).2

theorem away (a : Fin m → Fin 4) {c d : Fin 4} (h : c≠d) (i j) : coords a c i≠coords a d j :=
  fun e => h ((color_at a c i).symm.trans ((congrArg a e).trans (color_at a d j)))

theorem span (a : Fin m → Fin 4) (c : Fin 4) : coreSpan (K:=ZMod p) (coords a c) =
    CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) (positions a c) := by
  rw [coreSpan_eq]
  congr 1
  ext i
  simpa using Set.ext_iff.mp (range_coords a c) i

theorem core_positions (b c : Fin m → Bool) : positions (color b c) 0=sites b := by
  ext i
  cases h : b i <;> cases h' : c i <;> simp [positions,sites,color,h,h']

theorem retained_core (b c : Fin m → Bool) :
    DualMask.retained (p:=p) b = coreSpan (coords (color b c) 0) := by
  rw [span,core_positions]; rfl

theorem enlarged_positions (b c : Fin m → Bool) (i : Fin m) :
    SprinkledMask.joinMask b c i=true ↔ i ∈ Set.range (coords (color b c) 0) ∨ i ∈ Set.range (coords (color b c) 1) := by
  rw [range_coords,range_coords]
  cases h : b i <;> cases h' : c i <;> simp [SprinkledMask.joinMask,positions,color,h,h']

theorem corrected (a : Fin m → Fin 4) (J : UpperPairs (Fin m) → ZMod p) :
    let X := scheme (ZMod p) a
    ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J =
      schur (coords a 2) (coords a 1) (coords a 0) J := scheme_correct a J

/-- The physical query counts obey the card bound in a regular color assignment. -/
theorem lists (a : Fin m → Fin 4) (J : UpperPairs (Fin m) → ZMod p) (ℓ k : ℕ)
    (h : let X := scheme (ZMod p) a; J ∉ ListRecovery.badOn X.row X.col X.disjoint X.correction X.threshold ℓ k)
    (D : Fin (positions a 2).card → Finset (ZMod p)) (hD : ∀ i,(D i).card≤ℓ) :
    (univ.filter fun x : Fin (positions a 1).card → ZMod p =>
      (schur (coords a 2) (coords a 1) (coords a 0) J).toLin' x ∈
        ListRecovery.agreeing D (scheme (ZMod p) a).threshold).card ≤ p^k := by
  by_contra! bad
  apply h
  apply mem_filter.mpr
  refine ⟨mem_univ _,D,hD,?_⟩
  rw [ZMod.card,corrected a J]
  convert! bad using 1
  congr!

end Nonadditivity.ColorGeometry
