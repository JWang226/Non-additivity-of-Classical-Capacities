import Nonadditivity.RegularizedHolevo
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy
open scoped Matrix
noncomputable section

/-- For every sufficiently large prime and every sufficiently large even
coordinate count, a fraction at least 1-p/(p²-1)-o(1) of alternating forms
gives a physical channel pair whose three gaps are bounded above and below
linearly in both input and full output qubits, with one common coefficient. -/
theorem Nonadditivity.nonadditiveTypicalExtensiveGaps :
    ∀ (p : ℕ) [Fact p.Prime], 10^8 ≤ Real.log (p : ℝ) →
    ∃ c : ℝ, 0 < c ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      let m := 2*k
      let h := Nat.sqrt p
      let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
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
            let T := FiniteQuantumChannel.ofKraus P
            let S := FiniteQuantumChannel.ofKraus Q
            let J := FiniteQuantumChannel.ofKraus (P.tensor Q)
            let inputQubits := Nonadditivity.Scalar.log2 (Fintype.card J.Input)
            let outputQubits := Nonadditivity.Scalar.log2 (Fintype.card J.Output)
            let extensive := fun gap : ℝ =>
              (c * inputQubits ≤ gap ∧ c * outputQubits ≤ gap) ∧
              (gap ≤ inputQubits ∧ gap ≤ outputQubits)
            let capacityGap := J.regularizedHolevo - T.regularizedHolevo - S.regularizedHolevo
            let holevoGap := J.chi - T.chi - S.chi
            let entropyGap := (P.minimumEntropy + Q.minimumEntropy -
              (P.tensor Q).minimumEntropy) / Real.log 2
            Fintype.card J.Input = p^m ∧ Fintype.card J.Output = (2*p*(p-1))^m ∧
              holevoGap = entropyGap ∧
              extensive capacityGap ∧ extensive holevoGap ∧ extensive entropyGap := by
  sorry
