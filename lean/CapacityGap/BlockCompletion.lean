import CapacityGap.BlockGeometry
import CapacityGap.PhysicalSprinkling
import CapacityGap.ChartTransport

/-! One fixed one-block completion rule gives bounded physical cores over every blocklength. -/
noncomputable section
namespace Nonadditivity.BlockCompletion
open Finset BlockGeometry BlockCoordinates PhysicalSprinkling
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]

/-- The retained Weyl-label cardinal is p raised to the actual number of retained sites. -/
theorem cardinality (b : Fin m → Bool) :
    Fintype.card (DualMask.retained (p:=p) b)=p^(sites b).card := by
  let e : DualMask.retained (p:=p) b ≃ ((sites b) → ZMod p) :=
    { toFun := fun x i => x.val i.val
      invFun := fun f => ⟨fun i => if h : i∈sites b then f ⟨i,h⟩ else 0,
        (mem_retained _ _).mpr (by intro i hi; simp [sites,hi])⟩
      left_inv := by
        intro x
        apply Subtype.ext; funext i
        by_cases h : i∈sites b
        · simp [h]
        · have hi : b i=false := by simpa [sites] using h
          simp [h,(mem_retained _ _).mp x.property i hi]
      right_inv := by intro f; funext i; simp [i.property] }
  simpa using Fintype.card_congr e

/-- The two-copy memory allowance in the physical Fourier record is exactly the completed
core rank times log p less twice its entropy deficit. -/
theorem memory {d r s : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] [Nonempty r] [Nonempty s]
    (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ) (b : Fin m → Bool)
    (hc : Fintype.card (DualMask.retained (p:=p) b)=Fintype.card r*Fintype.card r) (entropy : ℝ) :
    2*(entropy-Real.log (Fintype.card s)) =
      (sites b).card * Real.log (p:ℝ) - 2*(Real.log (Fintype.card d)-entropy) := by
  have cr := (cardinality (p:=p) b).symm.trans hc
  have cd := ChartTransport.size g
  rw [Fintype.card_prod] at cd
  have h : (p:ℝ)^(sites b).card = (Fintype.card r:ℝ)*Fintype.card r := by exact_mod_cast cr
  have h' := congrArg Real.log h
  have rr : (Fintype.card r:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ss : (Fintype.card s:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Real.log_pow,Real.log_mul rr rr] at h'
  rw [←cd,Nat.cast_mul,Real.log_mul rr ss]
  linarith

end Nonadditivity.BlockCompletion
