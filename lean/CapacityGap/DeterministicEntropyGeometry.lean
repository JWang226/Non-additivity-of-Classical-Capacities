import CapacityGap.QueryMasks
import CapacityGap.SprinkledGeometry

/-! Completed cores and Schur queries for a direct sum of different forms.
In the Fourier label, a row of block j reads only the word of block j. -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Geometry
open Finset BlockCoordinates BlockGeometry
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

def form (B : Fin n → LinearMap.BilinForm (ZMod p) E) : LinearMap.BilinForm (ZMod p) F :=
  ∑ i, (B i).compl₁₂ ((LinearMap.proj i).comp (blocks n m).toLinearMap)
    ((LinearMap.proj i).comp (blocks n m).toLinearMap)

theorem form_apply (B : Fin n → LinearMap.BilinForm (ZMod p) E) (x y : F) :
    form B x y = ∑ j, B j (blocks n m x j) (blocks n m y j) := by
  simp [form, LinearMap.sum_apply]

theorem pair_left (B : Fin n → LinearMap.BilinForm (ZMod p) E) (j : Fin n) (x : E) (v : F) :
    form B (single j x) v = B j x (blocks n m v j) := by
  simp [form_apply,single,Pi.single_apply,apply_ite,ite_apply]

theorem pair_right (B : Fin n → LinearMap.BilinForm (ZMod p) E) (j : Fin n) (x : E) (v : F) :
    form B v (single j x) = B j (blocks n m v j) x := by
  simp [form_apply,single,Pi.single_apply,apply_ite]

theorem alt (B : Fin n → LinearMap.BilinForm (ZMod p) E) (ha : ∀ j, (B j).IsAlt) :
    (form B).IsAlt := fun x => by
  rw [form_apply]
  exact sum_eq_zero fun j _ => ha j (blocks n m x j)

theorem nondegenerate (B : Fin n → LinearMap.BilinForm (ZMod p) E) (ha : ∀ j, (B j).IsAlt)
    (hn : ∀ j, (B j).Nondegenerate) : (form B).Nondegenerate := by
  apply (alt B ha).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply (blocks (p:=p) n m).injective
  rw [map_zero]
  funext j
  apply (hn j).1
  intro y
  rw [← pair_right]
  exact hx _

theorem orthogonal (B : Fin n → LinearMap.BilinForm (ZMod p) E) (S : Fin n → Submodule (ZMod p) E) :
    (form B).orthogonal (lift S) = lift (fun j => (B j).orthogonal (S j)) := by
  ext x
  rw [mem_lift]
  constructor
  · intro h i y hy
    exact (pair_left B i y x).symm.trans (h _ (single_mem S i hy))
  · intro h y hy
    change form B y x=0
    rw [form_apply]
    exact sum_eq_zero (fun i _ => h i _ ((mem_lift S y).mp hy i))

theorem completed (B : Fin n → LinearMap.BilinForm (ZMod p) E) (S : Fin n → Submodule (ZMod p) E)
    (hs : ∀ i, CoreCompletion.radical (B i) (S i)=⊥) :
    CoreCompletion.radical (form B) (lift S)=⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx,ho⟩
  apply (blocks (p:=p) n m).injective
  rw [map_zero]
  funext i
  have hh : blocks n m x i ∈ CoreCompletion.radical (B i) (S i) :=
    ⟨(mem_lift S x).mp hx i,fun y hy => (pair_right B i y x).symm.trans (ho _ (single_mem S i hy))⟩
  rwa [hs i] at hh

open RandomForm SchurProjection ChartWords
open scoped Classical Matrix
section Schur
variable {S A : Fin n → Type*}
    [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)] [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
variable (J : Fin n → UpperPairs (Fin m) → ZMod p) (core : ∀ i,S i ↪ Fin m) (col : ∀ i,A i ↪ Fin m)
    (hd : ∀ i s a, core i s≠col i a)
    (hi : ∀ i, IsUnit ((ChartCore.matrix (J i)).submatrix (core i) (core i)).det)

abbrev oneForm (j : Fin n) := (ChartCore.matrix (J j)).toBilin'
abbrev manyForm : LinearMap.BilinForm (ZMod p) (Fin (n*m) → ZMod p) := form (oneForm J)
abbrev coreSpace := lift (fun i => coreSpan (K:=ZMod p) (core i))
abbrev rangeSpace := lift (fun i => LinearMap.range (encode (J i) (core i) (col i)))

include hi in
omit [∀ i, DecidableEq (A i)] in
theorem range_le : rangeSpace J core col ≤ (manyForm (n:=n) J).orthogonal (coreSpace core) := by
  rw [show (manyForm (n:=n) J).orthogonal (coreSpace core)=_ from orthogonal (oneForm J) _]
  intro x hx
  exact (mem_lift _ _).mpr (fun i => residual_support (J i) (core i) (col i) (hi i) ((mem_lift _ _).mp hx i))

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
  let v (x : ∀ i,A i → ZMod p) := (blocks (p:=p) n m).symm (fun i => encode (J i) (core i) (col i) (x i))
  have hv (x) : v x ∈ rangeSpace J core col :=
    (mem_lift _ _).mpr (by intro i; simp only [v,LinearEquiv.apply_symm_apply]; exact ⟨x i,rfl⟩)
  let W : (∀ i,A i → ZMod p) →ₗ[ZMod p] support J core col :=
    { toFun := fun x => ⟨⟨v x,range_le J core col hi (hv x)⟩,hv x⟩
      map_add' := by
        intro x y
        apply Subtype.ext; apply Subtype.ext; apply (blocks (p:=p) n m).injective
        change blocks n m (v (x+y))=blocks n m (v x+v y)
        simp only [v,map_add,LinearEquiv.apply_symm_apply]
        exact funext (fun i => map_add (encode (J i) (core i) (col i)) (x i) (y i))
      map_smul' := by
        intro a x
        apply Subtype.ext; apply Subtype.ext; apply (blocks (p:=p) n m).injective
        change blocks n m (v (a • x))=blocks n m (a • v x)
        simp only [v,map_smul,LinearEquiv.apply_symm_apply]
        exact funext (fun i => map_smul (encode (J i) (core i) (col i)) a (x i)) }
  apply LinearEquiv.ofBijective W
  constructor
  · intro x y h
    have hh := congrArg (fun z : support J core col => blocks n m z.val.val) h
    change blocks n m (v x)=blocks n m (v y) at hh
    simp only [v,LinearEquiv.apply_symm_apply] at hh
    exact funext fun i => injective (J i) (core i) (col i) (hd i) (congrFun hh i)
  · intro z
    have h := (mem_lift _ _).mp z.property
    choose x hx using h
    refine ⟨x,Subtype.ext (Subtype.ext ?_)⟩
    change v x=z.val.val
    apply (blocks (p:=p) n m).symm_apply_eq.mpr
    exact funext hx

def query (j : Fin n) (i : Fin m) : (manyForm (n:=n) J).orthogonal (coreSpace core) :=
  ⟨single j (projected (J j) (core j) i),by
    rw [show (manyForm (n:=n) J).orthogonal (coreSpace core)=_ from orthogonal (oneForm J) _]
    exact single_mem _ j (projected_mem (J j) (core j) (hi j) i)⟩

/-- The residual commutator evaluates the Schur row of the actual local form. -/
theorem test (j : Fin n) {Q : Type*} [Fintype Q] [DecidableEq Q] (row : Q ↪ Fin m)
    (i : Q) (x : ∀ j,A j → ZMod p) :
    ((manyForm (n:=n) J).restrict ((manyForm (n:=n) J).orthogonal (coreSpace core)))
      (query J core hi j (row i)) (words J core col hd hi x).val =
      (SchurRectangle.schur row (col j) (core j) (J j)).toLin' (x j) i := by
  change form (oneForm J) (single j _) ((blocks n m).symm _) = _
  rw [pair_left,LinearEquiv.apply_symm_apply]
  exact ChartWords.test (J j) (core j) row (col j) (hi j) i (x j)

omit [∀ i, DecidableEq (A i)] in
theorem fresh (j : Fin n) (i : Fin m) (hS : ∀ s, i≠core j s) (hA : ∀ a, i≠col j a) :
    query J core hi j i ∉ support J core col := by
  intro h
  have hz := (mem_lift _ _).mp h j
  change blocks n m (single j (projected (J j) (core j) i)) j ∈ _ at hz
  simp only [single,LinearEquiv.apply_symm_apply,Pi.single_eq_same] at hz
  exact ResidualWords.fresh (J j) (core j) (col j) (hi j) i hS hA hz

include hi in
theorem retained (b : Fin n → Fin m → Bool)
    (hb : ∀ j i, b j i=true ↔ i∈Set.range (core j) ∨ i∈Set.range (col j)) :
    DualMask.retained (p:=p) (join b) = CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core) (support J core col) := by
  unfold CoreMaskTwirl.total
  rw [support_map J core col hi,BlockGeometry.retained,sup_lift]
  congr 1
  funext i
  rw [MaskWords.retained_split (core i) (col i) (b i) (hb i),MaskWords.split (J i) (core i) (col i)]


end Schur

open ChartCore SchurProjection RandomForm
variable {S : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

theorem block_update (J : Fin n → UpperPairs (Fin m) → ZMod p) (core : ∀ j,S j ↪ Fin m)
    (hi : ∀ j, IsUnit ((matrix (J j)).submatrix (core j) (core j)).det)
    (b : Fin (n*m) → Bool) (U : Submodule (ZMod p) ((manyForm (n:=n) J).orthogonal (coreSpace core)))
    (hb : DualMask.retained b=CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core) U)
    (j : Fin n) (i : Fin m) : DualMask.retained (Function.update b (finProdFinEquiv (j,i)) true)=
      CoreMaskTwirl.total (manyForm (n:=n) J) (coreSpace core)
        (U ⊔ Submodule.span (ZMod p) {query J core hi j i}) := by
  apply QueryMasks.update_of_projection _ _ b U hb
  have h (a : Fin n) (l : Fin m) : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) a l =
      if a=j then (Pi.single i 1 : Fin m → ZMod p) l else 0 := by
    change (Pi.single (finProdFinEquiv (j,i)) 1 : Fin (n*m) → ZMod p) (finProdFinEquiv (a,l))=_
    by_cases e : a=j <;> by_cases f : l=i <;> simp [Pi.single_apply,e,f,Prod.ext_iff]
  apply (mem_lift _ _).mpr
  intro a
  by_cases e : a=j
  · subst a
    have he : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) j=Pi.single i 1 := by funext l; simp [h]
    change blocks n m (_-single j (projected (J j) (core j) i)) j ∈ _
    rw [map_sub,Pi.sub_apply,he]
    simp only [single,LinearEquiv.apply_symm_apply,Pi.single_eq_same,projected,sub_sub_cancel]
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)
  · have he : blocks (p:=p) n m (Pi.single (finProdFinEquiv (j,i)) 1) a=0 := by funext l; simp [h,e]
    change blocks n m (_-single j (projected (J j) (core j) i)) a ∈ _
    rw [map_sub,Pi.sub_apply,he]
    simp [single,e]


end Nonadditivity.DeterministicEntropy.Geometry
