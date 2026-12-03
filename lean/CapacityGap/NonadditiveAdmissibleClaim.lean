import CapacityGap.NonadditiveTypicalClaim
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sort

/-! Model-level specification of admissibility in the Nonadditive supplement. All four
conditions concern a single alternating form in dimension m. -/
noncomputable section
namespace Nonadditivity.NonadditiveAdmissibility

open Finset Entropy
open scoped Classical Matrix

abbrev Forms (p m : ℕ) := {q : Fin m × Fin m // q.1 < q.2} → ZMod p

def matrix {p m : ℕ} (J : Forms p m) : Matrix (Fin m) (Fin m) (ZMod p) :=
  fun i j => if h : i < j then J ⟨(i,j),h⟩ else if h : j < i then -J ⟨(j,i),h⟩ else 0

/-- Radical of the form restricted to the vectors supported on T. -/
def radical {p m : ℕ} [Fact p.Prime] (J : Forms p m) (T : Finset (Fin m)) :
    Submodule (ZMod p) (Fin m → ZMod p) :=
  let S := Submodule.span (ZMod p) (Pi.basisFun (ZMod p) (Fin m) '' (T : Set (Fin m)))
  let B := (matrix J).toBilin'
  { carrier := {x | x ∈ S ∧ ∀ y ∈ S, B x y = 0}
    zero_mem' := by simp
    add_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨S.add_mem hx hy, fun z hz => by simp [hx' z hz, hy' z hz]⟩
    smul_mem' := by
      rintro a x ⟨hx, h⟩
      exact ⟨S.smul_mem a hx, fun y hy => by simp [h y hy]⟩ }

def boundedLists {p m : ℕ} [Fact p.Prime] (J : Forms p m) (words : ℕ) : Prop :=
  ∀ color : Fin m → Fin 4,
    let sites (c : Fin 4) := univ.filter fun i => color i = c
    let index (c : Fin 4) := ((sites c).orderEmbOfFin rfl).toEmbedding
    let M := matrix J
    let core := M.submatrix (index 0) (index 0)
    let Γ := M.submatrix (index 2) (index 1) -
      M.submatrix (index 2) (index 0) * core⁻¹ * M.submatrix (index 0) (index 1)
    (m : ℝ)/4 ≤ (sites 2).card → ((sites 1).card : ℝ)*Real.log p ≤ 200*m →
    IsUnit core.det → ∀ lists : Fin (sites 2).card → Finset (ZMod p),
    (∀ i, (lists i).card ≤ ⌈(p : ℝ)^((9 : ℝ)/10)⌉₊) →
    (univ.filter fun x : Fin (sites 1).card → ZMod p =>
      (7 : ℝ)/100*(sites 2).card ≤
        ((univ.filter fun i => Γ.toLin' x i ∈ lists i).card : ℝ)).card ≤ words

/-- The single-weight moment, the Bernoulli mean radical, and simultaneous
list recovery, in addition to nonsingularity of the original form. -/
def Admissible {p m : ℕ} [Fact p.Prime] (J : Forms p m) (words : ℕ) : Prop :=
  let k : ℝ := Nat.sqrt p
  let l := ((p : ℝ)-k)/((p : ℝ)+k^2-2*k)
  let u := ((p : ℝ)-k)/(k*((p : ℝ)-1))
  let B := (matrix J).toBilin'
  let V := Fin m → ZMod p
  let D := Fin (p^(m/2))
  LinearMap.ker B = ⊥ ∧
    (∃ W : V → Matrix D D ℂ, W 0 = 1 ∧
      (∀ v w, W v * W w = ZMod.stdAddChar (B v w/2) • W (v+w)) ∧
      (∀ v, W (-v) = (W v)ᴴ) ∧ (∀ v, (W v).trace = if v=0 then (Fintype.card D : ℂ) else 0) ∧
      ∀ n : ℕ, ∀ ρ : DensityMatrix (Fin (n+1) → D),
        (∑ v : Fin ((n+1)*m) → ZMod p, u^(univ.filter (fun i => v i ≠ 0)).card *
          Complex.normSq (ρ.matrix * Matrix.of (fun (i j : Fin (n+1) → D) =>
            ∏ a, W (fun b => v (finProdFinEquiv (a,b))) (i a) (j a))).trace) ≤
          Real.exp ((((n+1)*m : ℕ) : ℝ)*
            (Real.log (1+((p:ℝ)-1)*u^2)/2 + (m:ℝ)^(-(1/8:ℝ))))) ∧
    (∑ b : Fin m → Bool, (∏ i, if b i then l else 1-l) *
      (Module.finrank (ZMod p) (radical J (univ.filter (fun i => b i = true))) : ℝ)) ≤
        Real.sqrt m ∧ boundedLists J words

def wordBound (p : ℕ) := p^⌈300*(p:ℝ)/Real.log p⌉₊

end Nonadditivity.NonadditiveAdmissibility
