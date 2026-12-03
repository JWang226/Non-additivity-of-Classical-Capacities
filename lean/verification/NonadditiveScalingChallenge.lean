import Nonadditivity.RegularizedHolevo
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt

open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open scoped Matrix
noncomputable section

/-- All three gaps for the same physical mask and multiplier pair are bounded
above and below linearly in both qubit counts. Entropies and rates are in bits.
One positive coefficient serves every sufficiently large chart at fixed prime. -/
theorem Nonadditivity.nonadditiveExtensiveGaps :
    ∀ (p : ℕ) [Fact p.Prime], 10^8 ≤ Real.log (p : ℝ) →
    ∃ c : ℝ, 0 < c ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀,
      let m := 2 * (g+1)^2
      let h := Nat.sqrt p
      let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
      let d := Fin (p^(m/2))
      let V := Fin m → ZMod p
      let F := Fin m → (ZMod p)ˣ
      ∃ U : V → unitary (Matrix d d ℂ),
        (U 0 : Matrix d d ℂ) = 1 ∧
        (∀ v : V, v ≠ 0 → (U v : Matrix d d ℂ).trace = 0) ∧
        (∀ v w : V, ∃ z : ℂ, Complex.normSq z = 1 ∧
          (U v : Matrix d d ℂ) * U w = z • (U (v+w) : Matrix d d ℂ)) ∧
      ∃ P : KrausChannel d ((Fin m → Bool) × d) (Fin m → Bool × ZMod p),
      ∃ Q : KrausChannel d (F × d) (F × (Fin m → Fin h)),
        (∀ k b i j, P.kraus k (b,i) j =
          if (Prod.fst ∘ k) = b then
            (Real.sqrt (∏ t, (if (k t).1 then l else 1-l) / (p : ℝ)) : ℂ) *
              (U (fun t => if (k t).1 then 0 else (k t).2) : Matrix d d ℂ) i j
          else 0) ∧
        (∀ (k : F × (Fin m → Fin h)) a i j, Q.kraus k (a,i) j =
          if k.1 = a then
            (Real.sqrt ((Fintype.card (F × (Fin m → Fin h)) : ℝ)⁻¹) : ℂ) *
              (starRingEnd ℂ) ((U (fun t => (k.1 t : ZMod p) * ((k.2 t).val : ZMod p)) :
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
