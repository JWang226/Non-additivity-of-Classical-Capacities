import Nonadditivity.Channels
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Nonadditivity.Channels
open scoped Matrix

/-- The mask sets the sampled displacement to zero on retained coordinates. -/
noncomputable def FrozenCoreTest.channel {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] (b : Fin m → Bool)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) :=
  KrausChannel.uniformUnitary (fun (y : Fin m → ZMod p) => U (fun j => if b j then 0 else y j))

theorem Nonadditivity.MaskIntersection.completed_mask_test {p m : ℕ} [NeZero p] {d : Type*}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v w, ((W v)ᴴ * W w).trace = if v = w then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ j, y j * v j) • W v)
    (T C : Fin m → Bool) (extendsMask : ∀ j, T j = true → C j = true)
    (i : Fin m) (outside : C i = false) (L : Matrix d d ℂ)
    (localTest : (FrozenCoreTest.channel (Function.update T i true) U).map L = L) :
    (FrozenCoreTest.channel C U).map L = (FrozenCoreTest.channel T U).map L := by
  sorry
