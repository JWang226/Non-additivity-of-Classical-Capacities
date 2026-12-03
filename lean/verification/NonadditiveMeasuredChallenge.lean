import Nonadditivity.RegularizedHolevo
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt

open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy
open scoped Matrix
noncomputable section

/-- One fixed finite pair, uniformly weighted normalized Bell inputs and a
single orthonormal measurement. The Shannon mutual information of the Born
outcomes equals the Bell rate in bits and exceeds both separate capacities
added together. The two output relabelings just regroup the public records. -/
theorem Nonadditivity.nonadditiveMeasuredSeparation :
    ∃ p : ℕ, ∃ prime : p.Prime,
      letI : Fact p.Prime := ⟨prime⟩
      10^8 ≤ Real.log (p : ℝ) ∧ ∃ g : ℕ,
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
        let M := Fin m → Bool
        let O := (M × F) × V
        let T := FiniteQuantumChannel.ofKraus P
        let S := FiniteQuantumChannel.ofKraus Q
        ∃ e : (d × d) ≃ V,
          let N := (((P.tensor Q).reindex (Equiv.refl _) (Equiv.prodProdProdComm M d F d)).reindex
            (Equiv.refl _) ((Equiv.refl (M × F)).prodCongr e))
          let amp := fun (a : V) (x : d × d) =>
            (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ) * (U a : Matrix d d ℂ) x.1 x.2
          ∃ code : V → DensityMatrix (d × d),
            (∀ a, (code a).matrix = Matrix.vecMulVec (amp a) (star (amp a))) ∧
          ∃ D : unitary (Matrix O O ℂ),
            (∀ (f f' : M × F) (y a : V), (D : Matrix O O ℂ) (f,y) (f',a) =
              if f=f' then amp a (e.symm y) else 0) ∧
            let law := fun (a : V) (o : O) =>
              (((star D : Matrix O O ℂ) * (N.output (code a)).matrix * (D : Matrix O O ℂ)) o o).re
            let information := (shannon (fun o => ∑ a, (Fintype.card V : ℝ)⁻¹ * law a o) -
              ∑ a, (Fintype.card V : ℝ)⁻¹ * shannon (law a)) / Real.log 2
            information = R ∧ T.regularizedHolevo + S.regularizedHolevo < information := by
  sorry
