import Nonadditivity.RegularizedHolevo
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt

open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open scoped Matrix
noncomputable section

/-- The Nonadditive mask and multiplier channels, including both public records, on
an unbounded family of sizes. The positive margin is in bits per coordinate.
The separate blocklengths are indexed from zero (index r denotes r+1 uses).
The Kraus entries are specified independently of the implementation. -/
theorem Nonadditivity.nonadditiveDilationSeparation :
    ∀ (p : ℕ) [Fact p.Prime], 10^8 ≤ Real.log (p : ℝ) →
    ∃ c : ℝ, 0 < c ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀,
      let m := 2 * (g+1)^2
      let h := Nat.sqrt p
      let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
      let d := Fin (p^(m/2))
      let V := Fin m → ZMod p
      let F := Fin m → (ZMod p)ˣ
      let R := (m : ℝ) * l * Real.log ((p : ℝ)/h) / Real.log 2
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
        Fintype.card J.Input = p^m ∧ Fintype.card J.Output = (2*p*(p-1))^m ∧
        T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*c ≤ R ∧
        (∀ r s : ℕ, normalizedPowerHolevo P r + normalizedPowerHolevo Q s + (m : ℝ)*c ≤ R) ∧
        R ≤ J.chi := by
  sorry
