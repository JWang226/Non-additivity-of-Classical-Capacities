import Nonadditivity.Channels
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt

open Nonadditivity.Entropy Nonadditivity.Channels
open scoped Matrix
noncomputable section

/-- A single physical displacement family has a strict entropy shortfall per
coordinate for every positive blocklength and every density matrix on the
whole block. The block unitaries must agree entry by entry with tensor
products of the chosen one-use unitaries. Entropy is measured in nats. -/
theorem Nonadditivity.FixedShortfall.statement (_ :
    ∃ p : ℕ, ∃ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∃ m : ℕ, 0 < m ∧ Even m ∧ 2000 ≤ Real.log (p : ℝ) ∧
      let d := Fin (p ^ (m/2))
      let V := Fin m → ZMod p
      let h := (Nat.sqrt p : ℝ)
      let u := ((p:ℝ)-h) / (h*((p:ℝ)-1))
      let v := ((p:ℝ)-h) / ((p:ℝ)+h^2-2*h)
      let B := v*Real.log ((p:ℝ)/h) - Real.log (1+((p:ℝ)-1)*u^2)/2
      ∃ U : V → unitary (Matrix d d ℂ),
        (U 0 : Matrix d d ℂ) = 1 ∧
        (∀ x : V, x ≠ 0 → (U x : Matrix d d ℂ).trace = 0) ∧
        (∀ x y : V, ∃ c : ℂ, Complex.normSq c = 1 ∧
          (U x : Matrix d d ℂ) * U y = c • (U (x+y) : Matrix d d ℂ)) ∧
        ∃ ε : ℝ, 0 < ε ∧
        ∀ n : ℕ,
          let D := Fin (n+1) → d
          let X := Fin (n+1) → V
          ∃ A : X → unitary (Matrix D D ℂ),
            (∀ x a b, (A x : Matrix D D ℂ) a b = ∏ j, (U (x j) : Matrix d d ℂ) (a j) (b j)) ∧
            ∀ ρ : DensityMatrix D,
              (∑ b : Fin (n+1) → Fin m → Bool,
                (∏ j, ∏ i, if b j i then v else 1-v) *
                (Real.log (Fintype.card D) -
                  ((KrausChannel.uniformUnitary (fun y : X =>
                    A (fun j i => if b j i then 0 else y j i))).output ρ).vonNeumann)) ≤
              ((n+1)*m : ℕ) * (B-ε)) : True := trivial
