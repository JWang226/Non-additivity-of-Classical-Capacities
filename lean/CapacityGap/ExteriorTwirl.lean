import CapacityGap.MaskAction
import Mathlib.Logic.Equiv.Fintype

/-! Exact reduction of all masked Kraus maps to the exterior coordinates of
a fixed core, including the empty exterior. The input matrix is unrestricted. -/
noncomputable section
namespace Nonadditivity.ExteriorTwirl
open Channels
open scoped Matrix
variable {m r p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

def extend (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (x : Fin r → ZMod p) :
    Fin m → ZMod p := fun i => if hi : i ∈ S then 0 else x (e.symm ⟨i,hi⟩)

def liftMask (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (b : Fin r → Bool) :
    Fin m → Bool := fun i => if hi : i ∈ S then true else b (e.symm ⟨i,hi⟩)

omit [NeZero p] in
theorem extend_add (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (x y : Fin r → ZMod p) :
    extend S e (x+y) = extend S e x + extend S e y := by
  funext i; by_cases h : i ∈ S <;> simp [extend,h]

theorem uniform_pullback {G K T : Type*} [Fintype G] [Fintype K] [Fintype T]
    [Nonempty G] [Nonempty K] [Nonempty T] (e : G ≃ K × T)
    (u : T → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ) :
    (KrausChannel.uniformUnitary (fun g => u (e g).2)).map X =
      (KrausChannel.uniformUnitary u).map X := by
  let h (x : T) := (u x : Matrix d d ℂ) * X * (u x : Matrix d d ℂ)ᴴ
  have hc : Fintype.card G = Fintype.card K * Fintype.card T := by
    simpa using Fintype.card_congr e
  have gm : (∑ g, h (e g).2) = (Fintype.card K) • ∑ t, h t := by
    rw [e.sum_comp (fun kt => h kt.2),Fintype.sum_prod_type]
    simp
  simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, ← Finset.smul_sum]
  change _ • (∑ g, h (e g).2) = _ • ∑ t, h t
  rw [gm,hc]
  rw [← Nat.cast_smul_eq_nsmul ℂ _ _, smul_smul]
  congr 1
  push_cast
  field_simp [Fintype.card_ne_zero]

theorem conditional_map (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S})
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (b : Fin r → Bool) (X : Matrix d d ℂ) :
    (MaskAction.conditionalChannel (liftMask S e b) U).map X =
      (MaskAction.conditionalChannel b (fun x => U (extend S e x))).map X := by
  classical
  let split := (Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ S) (fun _ => ZMod p)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr e.symm (Equiv.refl (ZMod p))))
  have out (y : Fin m → ZMod p) (j : Fin r) : (split y).2 j = y (e j).1 := rfl
  have maps (y : Fin m → ZMod p) : MaskAction.erase (liftMask S e b) y =
      extend S e (MaskAction.erase b (split y).2) := by
    funext i
    by_cases h : i ∈ S
    · simp [MaskAction.erase,liftMask,extend,h]
    · simp [MaskAction.erase,liftMask,extend,h,out]
  let u (x : Fin r → ZMod p) := U (extend S e (MaskAction.erase b x))
  have same : (fun y => U (MaskAction.erase (liftMask S e b) y)) = fun y => u (split y).2 :=
    funext fun y => congrArg U (maps y)
  change (KrausChannel.uniformUnitary _).map X = (KrausChannel.uniformUnitary u).map X
  rw [same]
  exact uniform_pullback split u X

end Nonadditivity.ExteriorTwirl
