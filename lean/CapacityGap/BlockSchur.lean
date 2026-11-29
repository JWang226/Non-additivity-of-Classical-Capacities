import CapacityGap.BlockGeometry
import CapacityGap.ResidualWords
import CapacityGap.CoreMaskTwirl

/-! Each query of the direct sum tests a word in its own block using the same one-block form. -/
noncomputable section
namespace Nonadditivity.BlockSchur
open Finset RandomForm BlockCoordinates BlockGeometry SchurProjection ChartWords
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime] {S A : Fin n → Type*}
    [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)] [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
variable (J : UpperPairs (Fin m) → ZMod p) (core : ∀ i,S i ↪ Fin m) (col : ∀ i,A i ↪ Fin m)
    (hd : ∀ i s a, core i s≠col i a)
    (hi : ∀ i, IsUnit ((ChartCore.matrix J).submatrix (core i) (core i)).det)

abbrev oneForm := (ChartCore.matrix J).toBilin'
abbrev manyForm : LinearMap.BilinForm (ZMod p) (Fin (n*m) → ZMod p) := form n (oneForm J)
abbrev coreSpace := lift (fun i => coreSpan (K:=ZMod p) (core i))
abbrev rangeSpace := lift (fun i => LinearMap.range (encode J (core i) (col i)))

include hi in
omit [∀ i, DecidableEq (A i)] in
theorem range_le : rangeSpace J core col ≤ (manyForm (n:=n) J).orthogonal (coreSpace core) := by
  rw [show (manyForm (n:=n) J).orthogonal (coreSpace core)=_ from orthogonal (oneForm J) _]
  intro x hx
  exact (mem_lift _ _).mpr (fun i => residual_support J (core i) (col i) (hi i) ((mem_lift _ _).mp hx i))

def support := (rangeSpace J core col).comap ((manyForm (n:=n) J).orthogonal (coreSpace core)).subtype

include hi in
omit [∀ i, DecidableEq (A i)] in
theorem support_map :
    (support J core col).map ((manyForm (n:=n) J).orthogonal (coreSpace core)).subtype=rangeSpace J core col := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩; exact hw
  · intro x hx
    exact ⟨⟨x,range_le J core col hi hx⟩,hx,rfl⟩

/-- One Fourier word is a tuple of individual block words. -/
def words : (∀ i,A i → ZMod p) ≃ₗ[ZMod p] support J core col := by
  let v (x : ∀ i,A i → ZMod p) := (blocks (p:=p) n m).symm (fun i => encode J (core i) (col i) (x i))
  have hv (x) : v x ∈ rangeSpace J core col :=
    (mem_lift _ _).mpr (by intro i; simp only [v,LinearEquiv.apply_symm_apply]; exact ⟨x i,rfl⟩)
  let W : (∀ i,A i → ZMod p) →ₗ[ZMod p] support J core col :=
    { toFun := fun x => ⟨⟨v x,range_le J core col hi (hv x)⟩,hv x⟩
      map_add' := by
        intro x y
        apply Subtype.ext; apply Subtype.ext; apply (blocks (p:=p) n m).injective
        change blocks n m (v (x+y))=blocks n m (v x+v y)
        simp only [v,map_add,LinearEquiv.apply_symm_apply]
        exact funext (fun i => map_add (encode J (core i) (col i)) (x i) (y i))
      map_smul' := by
        intro a x
        apply Subtype.ext; apply Subtype.ext; apply (blocks (p:=p) n m).injective
        change blocks n m (v (a • x))=blocks n m (a • v x)
        simp only [v,map_smul,LinearEquiv.apply_symm_apply]
        exact funext (fun i => map_smul (encode J (core i) (col i)) a (x i)) }
  apply LinearEquiv.ofBijective W
  constructor
  · intro x y h
    have hh := congrArg (fun z : support J core col => blocks n m z.val.val) h
    change blocks n m (v x)=blocks n m (v y) at hh
    simp only [v,LinearEquiv.apply_symm_apply] at hh
    exact funext fun i => injective J (core i) (col i) (hd i) (congrFun hh i)
  · intro z
    have h := (mem_lift _ _).mp z.property
    choose x hx using h
    refine ⟨x,Subtype.ext (Subtype.ext ?_)⟩
    change v x=z.val.val
    apply (blocks (p:=p) n m).symm_apply_eq.mpr
    exact funext hx

def query (j : Fin n) (i : Fin m) : (manyForm (n:=n) J).orthogonal (coreSpace core) :=
  ⟨single j (projected J (core j) i),by
    rw [show (manyForm (n:=n) J).orthogonal (coreSpace core)=_ from orthogonal (oneForm J) _]
    exact single_mem _ j (projected_mem J (core j) (hi j) i)⟩

/-- Under the one physical chart at length n, the commutator in block j
is exactly the j-th one-block Schur query on x j. No other word enters. -/
theorem test (j : Fin n) {Q : Type*} [Fintype Q] [DecidableEq Q] (row : Q ↪ Fin m)
    (i : Q) (x : ∀ j,A j → ZMod p) :
    ((manyForm (n:=n) J).restrict ((manyForm (n:=n) J).orthogonal (coreSpace core)))
      (query J core hi j (row i)) (words J core col hd hi x).val =
      (SchurRectangle.schur row (col j) (core j) J).toLin' (x j) i := by
  change form n (oneForm J) (single j _) ((blocks n m).symm _) = _
  rw [pair_left,LinearEquiv.apply_symm_apply]
  exact ChartWords.test J (core j) row (col j) (hi j) i (x j)

omit [∀ i, DecidableEq (A i)] in
theorem fresh (j : Fin n) (i : Fin m) (hS : ∀ s, i≠core j s) (hA : ∀ a, i≠col j a) :
    query J core hi j i ∉ support J core col := by
  intro h
  have hz := (mem_lift _ _).mp h j
  change blocks n m (single j (projected J (core j) i)) j ∈ _ at hz
  simp only [single,LinearEquiv.apply_symm_apply,Pi.single_eq_same] at hz
  exact ResidualWords.fresh J (core j) (col j) (hi j) i hS hA hz

include hi in
theorem retained (b : Fin n → Fin m → Bool)
    (hb : ∀ j i, b j i=true ↔ i∈Set.range (core j) ∨ i∈Set.range (col j)) :
    DualMask.retained (p:=p) (join b) = CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core) (support J core col) := by
  unfold CoreMaskTwirl.total
  rw [support_map J core col hi,BlockGeometry.retained,sup_lift]
  congr 1
  funext i
  rw [MaskWords.retained_split (core i) (col i) (b i) (hb i),MaskWords.split J (core i) (col i)]

end Nonadditivity.BlockSchur
