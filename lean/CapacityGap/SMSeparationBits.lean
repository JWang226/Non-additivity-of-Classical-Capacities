import CapacityGap.SMRowSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Base

open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy
open scoped Matrix
noncomputable section

/-- The manuscript’s two Kraus laws, conditional entropy deficits, and rates in bits. -/
def Nonadditivity.Dilation.FormRatesBits (p m : ℕ) [Fact p.Prime] (δ : ℝ)
    (J : {q : Fin m × Fin m // q.1 < q.2} → ZMod p) : Prop :=
  let h := Nat.sqrt p
  let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
  let u := ((p : ℝ) - h) / ((h : ℝ)*((p : ℝ)-1))
  let θ := Real.logb 2 ((p : ℝ)/h)
  let V₂ := Real.logb 2 (1 + ((p : ℝ)-1)*u^2)/2
  let V₁ := l*θ - V₂
  let d := Fin (p^(m/2))
  let V := Fin m → ZMod p
  let F := Fin m → (ZMod p)ˣ
  let E := {q : Fin m × Fin m // q.1 < q.2}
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
            (Real.logb 2 (Fintype.card D) -
             ((KrausChannel.uniformUnitary (fun y : G =>
               A (fun i => if b i then 0 else y i))).output ρ).vonNeumann / Real.log 2)) ≤
            ((N*m : ℕ) : ℝ)*(V₁-δ)) ∧
    let T := FiniteQuantumChannel.ofKraus P
    let S := FiniteQuantumChannel.ofKraus Q
    let R := (m : ℝ)*l*θ
    T.regularizedHolevo ≤ (m : ℝ)*(V₁-δ) ∧
    S.regularizedHolevo ≤ (m : ℝ)*(V₂ + (m : ℝ)^(-(1/8 : ℝ))/Real.log 2) ∧
    (∀ r s : ℕ, normalizedPowerHolevo P r + normalizedPowerHolevo Q s +
      (m : ℝ)*δ/2 ≤ R) ∧
    T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*δ/2 ≤ R ∧
    R ≤ (P.tensor Q).holevoBits

namespace Nonadditivity
open NonadditiveAdmissibility
open scoped Classical

/-- Changing the entropy unit preserves every witness, including the tensor-power operators. -/
theorem Dilation.FormRates.toBits {p m : ℕ} [Fact p.Prime] {τ : ℝ} {J : Forms p m}
    (rates : Dilation.FormRates p m τ J) : Dilation.FormRatesBits p m (τ / Real.log 2) J := by
  obtain ⟨W,v,h0,hprod,hadj,htrace,hdual,U,hU,P,Q,hP,hQ,hmask,hcapP,hcapQ,hcodes,hcap,hbell⟩ := rates
  refine ⟨W,v,h0,hprod,hadj,htrace,hdual,U,hU,P,Q,hP,hQ,?_,?_,?_,?_,?_,?_⟩
  · intro n
    obtain ⟨A, tensor, deficit⟩ := hmask n
    refine ⟨A, tensor, fun ρ => ?_⟩
    have h := div_le_div_of_nonneg_right (deficit ρ) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [Finset.sum_div] at h
    convert h using 1
    · apply Finset.sum_congr rfl
      intro b _
      unfold Real.logb
      ring
    · dsimp only [Real.logb]
      ring
  · have h := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hcapP
    convert h using 1
    dsimp only [Real.logb]
    ring
  · have h := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hcapQ
    convert h using 1
    dsimp only [Real.logb]
    ring
  · intro r s
    convert hcodes r s using 1 <;> dsimp only [Real.logb] <;> ring
  · convert hcap using 1 <;> dsimp only [Real.logb] <;> ring
  · convert hbell using 1
    dsimp only [Real.logb]
    ring

/-- With the prime fixed, the same positive margin works for every admissible
form at all sufficiently large even dimensions. Each form supplies one pair
whose rate bounds hold for all independently chosen blocklengths. -/
theorem smRowAdmissibleSeparation_bits (p : ℕ) [Fact p.Prime] (big : 10^8 ≤ Real.log (p:ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ tolerance : ℝ, 0 < tolerance → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      (1 - (p:ℝ)/((p:ℝ)^2-1) - tolerance ≤
        ((Finset.univ.filter fun J : Forms p (2*k) => Admissible J (wordBound p)).card : ℝ) /
          Fintype.card (Forms p (2*k))) ∧
      ∀ J : Forms p (2*k), Admissible J (wordBound p) → Dilation.FormRatesBits p (2*k) δ J := by
  obtain ⟨τ, pos, eventuallyGood⟩ := smRowAdmissibleSeparation p big
  refine ⟨τ / Real.log 2, div_pos pos (Real.log_pos (by norm_num)), fun tolerance ht => ?_⟩
  obtain ⟨k₀, good⟩ := eventuallyGood tolerance ht
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨probability, rates⟩ := good k hk
  exact ⟨probability, fun J hJ => (rates J hJ).toBits⟩

end Nonadditivity
