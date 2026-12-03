import Nonadditivity.RegularizedHolevo
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy
open scoped Matrix
noncomputable section

/-- The probability and rate conclusions of the Nonadditive supplement for every
sufficiently large even size. The form, its Weyl realization and both channels
are fixed before any blocklength or input is chosen. All separate entropy
estimates in this statement are in nats; the joint Bell rate is in bits. -/
theorem Nonadditivity.nonadditiveTypicalDilationSeparation :
    ∀ (p : ℕ) [Fact p.Prime], 10^8 ≤ Real.log (p : ℝ) →
    ∃ τ : ℝ, 0 < τ ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := 2*k
      let h := Nat.sqrt p
      let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
      let u := ((p : ℝ) - h) / ((h : ℝ)*((p : ℝ)-1))
      let θ := Real.log ((p : ℝ)/h)
      let V₂ := Real.log (1 + ((p : ℝ)-1)*u^2)/2
      let V₁ := l*θ - V₂
      let d := Fin (p^(m/2))
      let V := Fin m → ZMod p
      let F := Fin m → (ZMod p)ˣ
      let E := {q : Fin m × Fin m // q.1 < q.2}
      let Forms := E → ZMod p
      ∃ good : Finset Forms,
        1 - (p : ℝ)/((p : ℝ)^2-1) - tolerance ≤ (good.card : ℝ)/Fintype.card Forms ∧
        ∀ J ∈ good,
          let B := fun v w : V =>
            ∑ q : E, J q * (v q.val.1 * w q.val.2 - v q.val.2 * w q.val.1)
          ∃ (W : V → Matrix d d ℂ) (v : V ≃ₗ[ZMod p] V),
            W 0 = 1 ∧
            (∀ x y, W x * W y = ZMod.stdAddChar (B x y/2) • W (x+y)) ∧
            (∀ x, W (-x) = (W x)ᴴ) ∧
            (∀ x, (W x).trace = if x=0 then (Fintype.card d : ℂ) else 0) ∧
            (∀ y w, B (v y) w = ∑ i, y i*w i) ∧
          ∃ U : V → unitary (Matrix d d ℂ), (∀ y, (U y : Matrix d d ℂ) = W (v y)) ∧
          ∃ P : KrausChannel d ((Fin m → Bool) × d) (Fin m → Bool × ZMod p),
          ∃ Q : KrausChannel d (F × d) (F × (Fin m → Fin h)),
            (∀ x b i j, P.kraus x (b,i) j =
              if (Prod.fst ∘ x) = b then
                (Real.sqrt (∏ t, (if (x t).1 then l else 1-l) / (p : ℝ)) : ℂ) *
                  (U (fun t => if (x t).1 then 0 else (x t).2) : Matrix d d ℂ) i j
              else 0) ∧
            (∀ (x : F × (Fin m → Fin h)) a i j, Q.kraus x (a,i) j =
              if x.1 = a then
                (Real.sqrt ((Fintype.card (F × (Fin m → Fin h)) : ℝ)⁻¹) : ℂ) *
                  (starRingEnd ℂ) ((U (fun t => (x.1 t : ZMod p) * ((x.2 t).val : ZMod p)) :
                    Matrix d d ℂ) i j)
              else 0) ∧
            (∀ n : ℕ,
              let N := n+1
              let D := Fin N → d
              let G := Fin (N*m) → ZMod p
              ∃ A : G → unitary (Matrix D D ℂ),
                (∀ x i j, (A x : Matrix D D ℂ) i j =
                  ∏ a, (U (fun t => x (finProdFinEquiv (a,t))) : Matrix d d ℂ) (i a) (j a)) ∧
                ∀ ρ : DensityMatrix D,
                  (∑ b : Fin (N*m) → Bool, (∏ i, if b i then l else 1-l) *
                    (Real.log (Fintype.card D) -
                     ((KrausChannel.uniformUnitary (fun y : G =>
                       A (fun i => if b i then 0 else y i))).output ρ).vonNeumann)) ≤
                    ((N*m : ℕ) : ℝ)*(V₁-τ)) ∧
            let T := FiniteQuantumChannel.ofKraus P
            let S := FiniteQuantumChannel.ofKraus Q
            let R := (m : ℝ)*l*θ/Real.log 2
            T.regularizedHolevo * Real.log 2 ≤ (m : ℝ)*(V₁-τ) ∧
            S.regularizedHolevo * Real.log 2 ≤ (m : ℝ)*(V₂ + (m : ℝ)^(-(1/8 : ℝ))) ∧
            (∀ r s : ℕ, normalizedPowerHolevo P r + normalizedPowerHolevo Q s +
              (m : ℝ)*τ/(2*Real.log 2) ≤ R) ∧
            T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*τ/(2*Real.log 2) ≤ R ∧
            R ≤ (P.tensor Q).holevoBits := by
  sorry
