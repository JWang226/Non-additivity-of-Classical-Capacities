import CapacityGap.GlobalRecovery

/-! Summing the per-word recovery costs at one fixed pair of masks. -/
noncomputable section
namespace Nonadditivity.RecoveryCost
open Finset
variable {X : Type*} [Fintype X] {n m : ℕ}

theorem bound (p : X → ℝ) (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) (q : Fin n → ℕ)
    (rank : Fin n → ℕ) (qerr : ∀ j,Fin (q j) → X → ℝ) (nonneg : ∀ j i x,0≤qerr j i x)
    (reg : Finset (Fin n)) (atom ao L ω : ℝ) (hA : 0≤atom) (hao : 0≤ao) (hω : 0≤ω)
    (size : ∀ j∈reg, (rank j:ℝ) ≤ ao*(m:ℝ))
    (coef : ∀ j∈reg, (rank j:ℝ)*(3*L/(q j:ℝ)) ≤ 49)
    (logCard : Fin n → ℝ) (alphabet : ∀ j,logCard j ≤ (m:ℝ)*L) :
    let cost (j : Fin n) (x : X) := if j∈reg then
      (atom+(rank j:ℝ)*(ω+Real.log 2))*p x+
        (rank j:ℝ)*(3*L/q j)*p x*(∑ i,qerr j i x)
      else (logCard j/3)*p x
    ∑ x,∑ j,cost j x ≤ (n:ℝ)*atom + (n:ℝ)*(ao*(m:ℝ))*(ω+Real.log 2) +
      49*(∑ j,∑ i,∑ x,p x*qerr j i x) + ((regᶜ.card:ℝ))*(m*L/3) := by
  intro cost
  let e (j : Fin n) := ∑ i,∑ x,p x*qerr j i x
  have e0 (j) : 0≤e j := sum_nonneg fun i _ => sum_nonneg fun x _ => mul_nonneg (hp x) (nonneg j i x)
  let base := atom+ao*(m:ℝ)*(ω+Real.log 2)
  have extra : 0≤ω+Real.log 2 := by positivity
  have b0 : 0≤base := add_nonneg hA (mul_nonneg (mul_nonneg hao (Nat.cast_nonneg _)) extra)
  have each (j : Fin n) : ∑ x,cost j x ≤ base+49*e j + (if j∈regᶜ then m*L/3 else 0) := by
    by_cases hj : j∈reg
    · simp only [cost,if_pos hj,mem_compl,Finset.sum_add_distrib,
        ← Finset.mul_sum,hs,mul_one]
      have err : (∑ x, (rank j:ℝ)*(3*L/q j)*p x*(∑ i,qerr j i x)) = (rank j:ℝ)*(3*L/q j)*e j := by
        simp only [e,mul_assoc,Finset.mul_sum]; rw [Finset.sum_comm (s:=univ) (t:=univ) (f:=fun x i =>
          (rank j:ℝ)*(3*L/q j*(p x*qerr j i x)))]
      rw [err]
      simp only [hj,not_true_eq_false,if_false,add_zero]
      dsimp only [base]
      linarith only [mul_le_mul_of_nonneg_right (size j hj) extra,mul_le_mul_of_nonneg_right (coef j hj) (e0 j)]
    · simp only [cost,if_neg hj,mem_compl,hj,not_false_eq_true,if_true,← Finset.mul_sum,hs,mul_one]
      linarith only [alphabet j,b0,e0 j]
  rw [Finset.sum_comm]
  have total := sum_le_sum (s:=univ) fun j _ => each j
  have compl : (∑ j, if j∈regᶜ then (m:ℝ)*L/3 else 0)= (regᶜ.card:ℝ)*(m*L/3) := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter,sum_const,nsmul_eq_mul]
  simp only [Finset.sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,compl] at total
  dsimp only [base,e] at total
  linarith only [total]

end Nonadditivity.RecoveryCost
