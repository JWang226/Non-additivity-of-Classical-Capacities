import CapacityGap.BlockCoordinates
import CapacityGap.DualMask

/-! Coordinate subspaces, annihilators and completed cores for repeated uses of a fixed form. -/
noncomputable section
namespace Nonadditivity.BlockGeometry
open Finset BlockCoordinates
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

def lift (S : Fin n → Submodule (ZMod p) E) : Submodule (ZMod p) F :=
  (Submodule.pi Set.univ S).comap (blocks (p:=p) n m).toLinearMap

theorem mem_lift (S : Fin n → Submodule (ZMod p) E) (x : F) :
    x ∈ lift S ↔ ∀ j, blocks n m x j ∈ S j := by simp [lift,Submodule.mem_pi]

def single (j : Fin n) (v : E) : F := (blocks n m).symm (Pi.single j v)

theorem single_mem (S : Fin n → Submodule (ZMod p) E) (j : Fin n) {v : E} (hv : v ∈ S j) :
    single j v ∈ lift S := by
  apply (mem_lift _ _).mpr
  intro i
  by_cases h : i=j
  · subst i; simpa [single] using hv
  · simp [single,h]

theorem pair_left (B : LinearMap.BilinForm (ZMod p) E) (j : Fin n) (x : E) (v : F) :
    form n B (single j x) v = B x (blocks n m v j) := by
  simp [form_apply,single,Pi.single_apply,apply_ite,ite_apply]

theorem pair_right (B : LinearMap.BilinForm (ZMod p) E) (j : Fin n) (x : E) (v : F) :
    form n B v (single j x) = B (blocks n m v j) x := by
  simp [form_apply,single,Pi.single_apply,apply_ite]

theorem orthogonal (B : LinearMap.BilinForm (ZMod p) E) (S : Fin n → Submodule (ZMod p) E) :
    LinearMap.BilinForm.orthogonal (form n B) (lift S) = lift (fun i => B.orthogonal (S i)) := by
  ext x
  rw [mem_lift]
  constructor
  · intro h i y hy
    exact (pair_left B i y x).symm.trans (h _ (single_mem S i hy))
  · intro h y hy
    change form n B y x=0
    rw [form_apply]
    exact sum_eq_zero (fun i _ => h i _ ((mem_lift S y).mp hy i))

theorem completed (B : LinearMap.BilinForm (ZMod p) E) (S : Fin n → Submodule (ZMod p) E)
    (hs : ∀ i, CoreCompletion.radical B (S i)=⊥) :
    CoreCompletion.radical (form n B) (lift S)=⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hx,ho⟩
  apply (blocks (p:=p) n m).injective
  rw [map_zero]
  funext i
  have hh : blocks n m x i ∈ CoreCompletion.radical B (S i) :=
    ⟨(mem_lift S x).mp hx i,fun y hy => (pair_right B i y x).symm.trans (ho _ (single_mem S i hy))⟩
  rwa [hs i] at hh

theorem sup_lift (S T : Fin n → Submodule (ZMod p) E) :
    lift S ⊔ lift T = lift (fun i => S i ⊔ T i) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    apply (mem_lift _ _).mpr
    intro i
    exact Submodule.mem_sup.mpr ⟨_,(mem_lift S _).mp hy i,_,(mem_lift T _).mp hz i,rfl⟩
  · intro h
    have hh (i : Fin n) := Submodule.mem_sup.mp ((mem_lift _ _).mp h i)
    choose y hy z hz hsum using hh
    refine Submodule.mem_sup.mpr ⟨(blocks n m).symm y,(mem_lift _ _).mpr (by simpa using hy),
      (blocks n m).symm z,(mem_lift _ _).mpr (by simpa using hz),?_⟩
    apply (blocks (p:=p) n m).injective
    simpa [map_add] using funext hsum

theorem mem_retained {I : Type*} [Fintype I] [DecidableEq I] (b : I → Bool) (v : I → ZMod p) :
    v ∈ DualMask.retained b ↔ ∀ i, b i=false → v i=0 := by
  constructor
  · intro h i hi
    have le : DualMask.retained (p:=p) b ≤ LinearMap.ker (LinearMap.proj i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hne : i≠j := fun e => by have hh := (mem_filter.mp hj).2; simp_all
      simp [LinearMap.mem_ker,Pi.basisFun_apply,hne]
    exact le h
  · intro h
    rw [←(Pi.basisFun (ZMod p) I).sum_repr v]
    apply Submodule.sum_mem
    intro i _
    cases hi : b i with
    | false => simp [h i hi]
    | true => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)

def join (b : Fin n → Fin m → Bool) (k : Fin (n*m)) : Bool :=
  b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem retained (b : Fin n → Fin m → Bool) :
    DualMask.retained (p:=p) (join b) = lift (fun j => DualMask.retained (b j)) := by
  ext x
  rw [mem_lift,mem_retained]
  simp_rw [mem_retained]
  constructor
  · intro h j i hi
    exact h (finProdFinEquiv (j,i)) (by simpa [join] using hi)
  · intro h k hk
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    exact h j i (by simpa [join] using hk)

end Nonadditivity.BlockGeometry
