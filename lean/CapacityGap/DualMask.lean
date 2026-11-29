import CapacityGap.ChartFourier
import CapacityGap.MaskAction
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Physical displacement coordinates for the masked channel, with its Heisenberg sign. -/
noncomputable section
namespace Nonadditivity.DualMask
open Finset CoreTensor Channels
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I d : Type*} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => I → ZMod p

/-- Convert a coordinate character to its symplectic representing vector. -/
def dual (B : LinearMap.BilinForm (ZMod p) E) (hn : B.Nondegenerate) : E ≃ₗ[ZMod p] E :=
  (dotProductEquiv (ZMod p) I).trans (B.toDual hn).symm

theorem pairing (B : LinearMap.BilinForm (ZMod p) E) (hn : B.Nondegenerate) (y v : E) :
    B (dual B hn y) v = ∑ i, y i * v i := by
  exact LinearMap.congr_fun ((B.toDual hn).apply_symm_apply ((dotProductEquiv (ZMod p) I) y)) v

/-- The negative sign gives the positive coordinate character in U* W(v) U. -/
def displacement (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (X : Representation B d) (y : E) : unitary (Matrix d d ℂ) :=
  ⟨X.W (-dual B hn y), WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero _⟩

omit [Nonempty d] in
theorem conjugation (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (h₂ : (2:ZMod p)≠0) (X : Representation B d) (y v : E) :
    (displacement B ha hn X y : Matrix d d ℂ)ᴴ * X.W v * (displacement B ha hn X y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • X.W v := by
  change (X.W (-dual B hn y))ᴴ * X.W v * X.W (-dual B hn y) = _
  simpa only [X.adjoint,Matrix.conjTranspose_conjTranspose,pairing B hn] using
    ChartFourier.conjugate B X ha h₂ (dual B hn y) v

/-- Retained coordinate labels span the reported mask. -/
def retained (mask : I → Bool) : Submodule (ZMod p) E :=
  CoreCompletion.maskSpan (Pi.basisFun (ZMod p) I) (univ.filter fun i => mask i=true)

/-- The dual displacements supported on erased coordinates are exactly the
annihilator of the retained Weyl-label subspace. -/
theorem annihilator (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (mask : I → Bool) (y : E) :
    -dual B hn y ∈ B.orthogonal (retained mask) ↔ ∀ i, mask i=true → y i=0 := by
  have pa (i : I) : B ((Pi.basisFun (ZMod p) I) i) (-dual B hn y)=y i := by
    rw [←ha.neg_eq,map_neg,LinearMap.neg_apply,neg_neg,pairing]
    simp [Pi.basisFun_apply,Pi.single_apply,mul_ite]
  constructor
  · intro h i hi
    have hm : (Pi.basisFun (ZMod p) I) i ∈ retained mask :=
      Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    exact (pa i).symm.trans (h _ hm)
  · intro h
    have hs : retained mask ≤ LinearMap.ker (B.flip (-dual B hn y)) := by
      apply Submodule.span_le.mpr
      rintro z ⟨i,hi,rfl⟩
      exact (pa i).trans (h i (mem_filter.mp hi).2)
    exact fun z hz => LinearMap.mem_ker.mp (hs hz)

def erase (mask : I → Bool) : E →ₗ[ZMod p] E where
  toFun y i := if mask i then 0 else y i
  map_add' y z := by ext i; cases hi : mask i <;> simp [hi]
  map_smul' c y := by ext i; cases hi : mask i <;> simp [hi]

def sample (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate) (mask : I → Bool) :
    E →ₗ[ZMod p] (B.orthogonal (retained mask)) where
  toFun y := ⟨-dual B hn (erase mask y), (annihilator B ha hn mask _).mpr (fun i hi => by simp [erase,hi])⟩
  map_add' y z := by ext1; simp [neg_add_rev,add_comm]
  map_smul' c y := by ext1; simp

theorem sample_onto (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate) (mask : I → Bool) :
    Function.Surjective (sample B ha hn mask) := by
  intro z
  let y := (dual B hn).symm (-z.val)
  have hy : -dual B hn y=z.val := by simp [y]
  have hz : ∀ i, mask i=true → y i=0 := (annihilator B ha hn mask y).mp (hy ▸ z.property)
  have he : erase mask y=y := by
    funext i
    cases hi : mask i <;> simp [erase,hi,hz i]
  refine ⟨y,Subtype.ext ?_⟩
  change -dual B hn (erase mask y)=z.val
  rw [he,hy]

/-- Uniform averaging over redundant coordinate masks is exactly uniform
on the image, including the trivial group. -/
theorem uniform_onto {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (s : G →+ H) (hs : Function.Surjective s) (F : H → ℂ) :
    (∑ g, F (s g))/(Fintype.card G : ℂ) = (∑ h, F h)/(Fintype.card H : ℂ) := by
  classical
  let c := (univ.filter (fun g : G => s g=0)).card
  have hf (h : H) : (univ.filter (fun g : G => s g=h)).card=c :=
    AddMonoidHom.card_fiber_eq_of_mem_range s (hs h) (hs 0)
  have sum' (f : H → ℂ) : (∑ g, f (s g)) = (c:ℂ)*(∑ h, f h) := by
    calc
      _ = ∑ g, ∑ h, if s g=h then f h else 0 := by simp
      _ = ∑ h, ∑ g, if s g=h then f h else 0 := sum_comm
      _ = ∑ h, (c:ℂ)*f h := by
        apply sum_congr rfl
        intro h _
        rw [←sum_filter]
        simp [hf]
      _ = _ := (Finset.mul_sum ..).symm
  have total : (Fintype.card G:ℂ) = c * Fintype.card H := by simpa using sum' (fun _ => 1)
  rw [sum',total]
  have hc : (c:ℂ) ≠ 0 := by
    intro e
    rw [e,zero_mul] at total
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) total
  field_simp

omit [Nonempty d] in
/-- The actual conditional Kraus channel is the uniform twirl on the
symplectic annihilator of the retained coordinates. -/
theorem conditional_eq {m : ℕ} (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (X : Representation B d) (mask : Fin m → Bool)
    (b : Matrix d d ℂ) :
    (MaskAction.conditionalChannel mask (displacement B ha hn X)).map b =
    (Fintype.card (B.orthogonal (retained mask)):ℂ)⁻¹ • ∑ z : B.orthogonal (retained mask),
      X.W z.val * b * (X.W z.val)ᴴ := by
  classical
  ext i j
  let F (z : B.orthogonal (retained mask)) := (X.W z.val*b*(X.W z.val)ᴴ) i j
  let s := sample B ha hn mask
  have h := uniform_onto s.toAddMonoidHom (sample_onto B ha hn mask) F
  simp only [MaskAction.conditionalChannel,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  change (∑ y, (1/(Fintype.card (Fin m → ZMod p):ℂ))*F (s y)) =
    (Fintype.card (B.orthogonal (retained mask)):ℂ)⁻¹ * ∑ z, F z
  rw [←Finset.mul_sum]
  simpa only [one_div,div_eq_inv_mul,mul_one] using h

end Nonadditivity.DualMask
