import CapacityGap.ListRecovery
import CapacityGap.AlternatingMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! An explicit principal Schur complement, indexed by independent upper entries. -/
noncomputable section
namespace Nonadditivity.SchurRectangle

open Finset ListRecovery RandomForm ChartCore

variable {K ι R A S : Type*} [Field K] [LinearOrder ι] [Fintype ι]
  [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- The full query-by-added rectangle after projection off the core. -/
def schur (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (J : UpperPairs ι → K) : Matrix R A K :=
  (matrix J).submatrix row col -
    (matrix J).submatrix row core * ((matrix J).submatrix core core)⁻¹ * (matrix J).submatrix core col

/-- The correction can be formed entirely using the entries outside the query-by-added block. -/
def correction (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (o : {e // e ∉ Set.range (rectangleEdges row col h)} → K) : Matrix R A K := by
  classical
  let H (e : UpperPairs ι) := if he : e ∉ Set.range (rectangleEdges row col h) then o ⟨e,he⟩ else 0
  exact -((matrix H).submatrix row core * ((matrix H).submatrix core core)⁻¹ * (matrix H).submatrix core col)

omit [Fintype ι] [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
private theorem outside (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (hr : ∀ i j, core i ≠ row j) (hc : ∀ i j, core i ≠ col j)
    (i : S) (e : UpperPairs ι) (he : e.val.1 = core i ∨ e.val.2 = core i) :
    e ∉ Set.range (rectangleEdges row col h) := by
  rintro ⟨⟨r,c⟩,rfl⟩
  dsimp [rectangleEdges] at he
  split_ifs at he with hrc
  · rcases he with he|he
    · exact hr i r he.symm
    · exact hc i c he.symm
  · rcases he with he|he
    · exact hc i c he.symm
    · exact hr i r he.symm

omit [Fintype ι] [DecidableEq R] [DecidableEq A] in
/-- The actual signed upper-coordinate Schur complement equals the tested
corrected rectangle. Singular core minors are allowed by the matrix inverse
convention; the geometric application uses nonsingular ones. -/
theorem corrected_eq (row : R ↪ ι) (col : A ↪ ι) (core : S ↪ ι) (h : ∀ i j, row i ≠ col j)
    (hr : ∀ i j, core i ≠ row j) (hc : ∀ i j, core i ≠ col j) (J : UpperPairs ι → K) :
    correctedRectangle row col h (correction row col core h) J = schur row col core J := by
  classical
  let E := Set.range (rectangleEdges row col h)
  let H (e : UpperPairs ι) := if e ∉ E then J e else 0
  have same (i j : ι) (w : ∃ v, i = core v ∨ j = core v) : matrix H i j = matrix J i j := by
    rcases w with ⟨v,hv⟩
    rcases lt_trichotomy i j with hij|hij|hij
    · have he := outside row col core h hr hc v ⟨(i,j),hij⟩ hv
      change ⟨(i,j),hij⟩ ∉ E at he
      simp only [matrix,dif_pos hij,H,if_pos he]
    · simp [matrix,hij]
    · have he := outside row col core h hr hc v ⟨(j,i),hij⟩ hv.symm
      change ⟨(j,i),hij⟩ ∉ E at he
      simp only [matrix,dif_neg hij.not_gt,dif_pos hij,H,if_pos he]
  have hrc : (matrix H).submatrix row core = (matrix J).submatrix row core :=
    Matrix.ext fun _ j => same _ _ ⟨j,Or.inr rfl⟩
  have hcc : (matrix H).submatrix core core = (matrix J).submatrix core core :=
    Matrix.ext fun i _ => same _ _ ⟨i,Or.inl rfl⟩
  have hca : (matrix H).submatrix core col = (matrix J).submatrix core col :=
    Matrix.ext fun i _ => same _ _ ⟨i,Or.inl rfl⟩
  ext i j
  change (if row i < col j then J (rectangleEdges row col h (i,j))
      else -J (rectangleEdges row col h (i,j))) + _ = _
  have he : correction row col core h (fun e => J e.val) =
      -((matrix H).submatrix row core * ((matrix H).submatrix core core)⁻¹ * (matrix H).submatrix core col) := by
    rfl
  rw [he,hrc,hcc,hca]
  by_cases hh : row i < col j
  · simp [rectangleEdges,schur,hh,matrix,sub_eq_add_neg]
  · have hh' := lt_of_le_of_ne (le_of_not_gt hh) (h i j).symm
    simp [rectangleEdges,schur,hh,hh',matrix,sub_eq_add_neg]

/-- Four colors encode the core, added, query, and unused coordinates. -/
def positions {m : ℕ} (a : Fin m → Fin 4) (c : Fin 4) : Finset (Fin m) :=
  univ.filter fun i => a i=c

private def enumerate {m : ℕ} (a : Fin m → Fin 4) (c : Fin 4) :
    Fin (positions a c).card ↪ Fin m := ((positions a c).orderEmbOfFin rfl).toEmbedding

private theorem enumerate_apart {m : ℕ} (a : Fin m → Fin 4) {c d : Fin 4} (h : c≠d)
    (i : Fin (positions a c).card) (j : Fin (positions a d).card) :
    enumerate a c i ≠ enumerate a d j := by
  intro he
  have hc := (mem_filter.mp ((positions a c).orderEmbOfFin_mem rfl i)).2
  have hd := (mem_filter.mp ((positions a d).orderEmbOfFin_mem rfl j)).2
  change a (enumerate a c i) = c at hc
  change a (enumerate a d j) = d at hd
  exact h (hc.symm.trans ((congrArg a he).trans hd))

/-- The tested list-recovery assignment for the actual Schur complement,
with the exact ceiling of the agreement threshold. -/
def scheme (K : Type*) [Field K] {m : ℕ} (a : Fin m → Fin 4) : Assignment K m where
  queries := (positions a 2).card
  added := (positions a 1).card
  threshold := ⌈(9:ℝ)/100*(positions a 2).card⌉₊
  row := enumerate a 2
  col := enumerate a 1
  disjoint := enumerate_apart a (by decide : (2:Fin 4) ≠ 1)
  correction := correction (enumerate a 2) (enumerate a 1) (enumerate a 0) (enumerate_apart a (by decide))

/-- The broadcast correction in the four-color scheme evaluates to the
full Schur complement of the realized form on those same three sets. -/
theorem scheme_correct {m : ℕ} (a : Fin m → Fin 4) (J : UpperPairs (Fin m) → K) :
    correctedRectangle (scheme K a).row (scheme K a).col (scheme K a).disjoint (scheme K a).correction J =
    schur (enumerate a 2) (enumerate a 1) (enumerate a 0) J :=
  corrected_eq _ _ _ _ (enumerate_apart a (by decide)) (enumerate_apart a (by decide)) _

/-- The full set of colorings obeying the row and column bounds. -/
def regular (p m : ℕ) : Finset (Fin m → Fin 4) := by
  classical
  exact univ.filter fun a => (48:ℝ)/100*m ≤ (positions a 2).card ∧
    ((positions a 1).card:ℝ)*Real.log (p:ℝ) ≤ (78:ℝ)/10*m

theorem regular_sizes (K : Type*) [Field K] {p m : ℕ} (a : Fin m → Fin 4)
    (ha : a ∈ regular p m) :
    (48:ℝ)/100*m ≤ (scheme K a).queries ∧
      ((scheme K a).added:ℝ)*Real.log (p:ℝ) ≤ (78:ℝ)/10*m ∧
      (9:ℝ)/100*(scheme K a).queries ≤ (scheme K a).threshold ∧ (scheme K a).threshold ≤ (scheme K a).queries := by
  obtain ⟨hq,hb⟩ := (mem_filter.mp ha).2
  exact ⟨hq,hb,Nat.le_ceil _,Nat.ceil_le.mpr (by dsimp [scheme]; linarith only [Nat.cast_nonneg (positions a 2).card (α:=ℝ)])⟩

end Nonadditivity.SchurRectangle
