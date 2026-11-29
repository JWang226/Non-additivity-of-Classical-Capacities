import CapacityGap.BlockWeyl

/-! Tensor-power Weyl charts in the finite coordinate format of the masked Kraus channel. -/
noncomputable section
namespace Nonadditivity.BlockCoordinates
open CoreTensor
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- Flatten block number followed by coordinate number using the canonical finite product. -/
def blocks (n m : ℕ) : (Fin (n*m) → ZMod p) ≃ₗ[ZMod p] (Fin n → Fin m → ZMod p) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := funext (fun k => congrArg x (finProdFinEquiv.apply_symm_apply k))
  right_inv x := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def form (n : ℕ) (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) :=
  (BlockWeyl.form n B).compl₁₂ (blocks (p:=p) n m).toLinearMap (blocks (p:=p) n m).toLinearMap

theorem form_apply (n : ℕ) (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (x y) :
    form n B x y = ∑ i, B (blocks n m x i) (blocks n m y i) := BlockWeyl.form_apply .. 

theorem alt (n : ℕ) (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p)) (ha : B.IsAlt) :
    (form n B).IsAlt := fun v => BlockWeyl.alt n B ha (blocks n m v)

theorem nondegenerate (n : ℕ) (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) : (form n B).Nondegenerate := by
  apply (alt n B ha).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  apply (blocks (p:=p) n m).injective
  rw [map_zero]
  apply (BlockWeyl.nondegenerate n B ha hn).1
  intro y
  obtain ⟨u,rfl⟩ := (blocks (p:=p) n m).surjective y
  exact hx u

/-- No representation is selected afresh at a new blocklength. -/
def representation (n : ℕ) (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (X : Representation B d) : Representation (form n B) (Fin n → d) := by
  let e := blocks (p:=p) n m
  let Y := BlockWeyl.representation n B X
  refine ⟨fun v => Y.W (e v),by simpa only [map_zero] using Y.zero,?_,?_,?_⟩
  · intro v w
    simpa only [map_add] using Y.mul (e v) (e w)
  · intro v
    simpa only [map_neg] using Y.adjoint (e v)
  · intro v
    simpa only [map_eq_zero_iff _ e.injective] using Y.trace (e v)

theorem physical (n : ℕ) (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (X : Representation B d) (v : Fin (n*m) → ZMod p) :
    (representation n B X).W v = Moment.blockTensor (fun j => X.W (blocks n m v j)) := rfl

omit [DecidableEq d] in
theorem cardinality (n : ℕ) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d) :
    Fintype.card (Fin (n*m) → ZMod p) = Fintype.card (Fin n → d)*Fintype.card (Fin n → d) :=
  (Fintype.card_congr (blocks (p:=p) n m).toEquiv).trans (BlockWeyl.cardinality n hd)

end Nonadditivity.BlockCoordinates
