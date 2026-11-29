import CapacityGap.BlockRecovery

/-! One information inequality for all blocks of the same joint word and
the same memory. Exceptional blocks are charged their own alphabet cost. -/
noncomputable section
namespace Nonadditivity.GlobalRecovery
open Finset Entropy TreeBudget PosteriorEntropy
open scoped Matrix MatrixOrder ComplexOrder

variable {X K d : Type*} [Fintype X] [DecidableEq X] [Field K] [Fintype K] [DecidableEq K]
    [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq X] in
theorem joint_word {n : ℕ} (V : Fin n → Type*) [∀ j,AddCommGroup (V j)] [∀ j,Module K (V j)]
    [∀ j,FiniteDimensional K (V j)] [∀ j,Fintype (V j)] [∀ j, DecidableEq (V j)]
    (f : ∀ j, X → V j) (inj : ∀ x y, (∀ j, f j x=f j y) → x=y)
    (q : Fin n → ℕ) (g : ∀ j, Fin (q j) → V j →ₗ[K] K) (E : ∀ j, Fin (q j) → K → Matrix d d ℂ)
    (p : X → ℝ) (hp : ∀ x,0≤p x) (hs : ∑ x,p x=1) (ρ : X → DensityMatrix d)
    (L B H ω : ℝ) (hL : L=Real.log (Fintype.card K)) (hpos : 0<L) (hB : 0<B)
    (hH : 1≤H) (hω : 0≤ω) (smallH : Real.log H≤L/2)
    (reg : Finset (Fin n)) (hq : ∀ j∈reg,0<q j)
    (h₀ : ∀ j∈reg, ∀ i y,0≤E j i y) (h₁ : ∀ j∈reg, ∀ i y,E j i y≤1)
    (pack : ∀ j∈reg, ∀ i, ∑ y, E j i y ≤ (H*Real.exp ω) • (1 : Matrix d d ℂ))
    (recover : ∀ j∈reg, ∀ Z : Fin (q j) → Finset K, (∀ i, ((Z i).card:ℝ) ≤ Real.exp (7*L/8)) →
      ((univ.filter (fun v : V j => (9:ℝ)/100*q j ≤ (univ.filter (fun i => g j i v∈Z i)).card)).card:ℝ)≤B) :
    let e := fun j (i : Fin (q j)) (x : X) => 1-((ρ x).matrix*E j i (g j i (f j x))).trace.re
    let cost := fun j (x : X) => if j∈reg then
      ((Real.log 2/3)*(200*B)+(Module.finrank K (V j):ℝ)*(ω+Real.log 2))*p x+
        (Module.finrank K (V j):ℝ)*(3*L/q j)*p x*(∑ i,e j i x)
      else (Real.log (Fintype.card (V j))/3)*p x
    shannon p/3-(∑ x, ∑ j,cost j x) ≤
      (DensityMatrix.mixture p hp hs ρ).vonNeumann-(∑ x,p x*(ρ x).vonNeumann) := by
  intro e cost
  let D := score p hp ρ
  have leaf (s : Finset X) (h : s.card≤1) : 0≤D s := by
    rcases s.eq_empty_or_nonempty with z|⟨x,hx⟩
    · rw [z]; exact (TreeNodes.zero_score p hp ρ _ (by simp [mass])).ge
    · have eq : s={x} := Finset.Subset.antisymm
          (fun y hy => mem_singleton.mpr ((card_le_one.mp h) y hy x hx)) (singleton_subset_iff.mpr hx)
      rw [eq]; exact (TreeNodes.singleton_score p hp ρ x).ge
  have node (j : Fin n) (s : Finset X) : (∑ y, D (cell s (f j) y))-(∑ x∈s,cost j x) ≤ D s := by
    by_cases positive : 0<mass p s
    · by_cases hj : j∈reg
      · have r := BlockRecovery.regular (hq j hj) p hp ρ s (f j) positive (g j) (E j) (h₀ j hj)
          (h₁ j hj) L B H ω hL hpos hB hH hω smallH (pack j hj) (recover j hj)
        dsimp only at r
        have book : (∑ x ∈ s,cost j x) =
            ((Real.log 2/3)*(200*B)+(Module.finrank K (V j):ℝ)*(ω+Real.log 2))*mass p s+
            (Module.finrank K (V j):ℝ)*(3*L/q j)*(∑ i,∑ x∈s, p x*e j i x) := by
          simp only [cost,if_pos hj,Finset.sum_add_distrib,mass,Finset.mul_sum,mul_assoc]
          rw [Finset.sum_comm (s:=univ) (t:=s)]
        exact book ▸ r
      · have ex := BlockRecovery.exceptional p hp ρ s (f j) positive
        simpa only [D,cost,if_neg hj,mass,Finset.mul_sum] using ex
    · have zero : mass p s=0 := le_antisymm (le_of_not_gt positive) (sum_nonneg fun x _ => hp x)
      have zv (x : X) (hx : x∈s) : p x=0 :=
        le_antisymm (zero ▸ (single_le_sum (f:=p) (fun y _ => hp y) hx : p x ≤ mass p s)) (hp x)
      have zc (y : V j) : mass p (cell s (f j) y)=0 :=
        le_antisymm (zero ▸ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hp x :
          mass p (cell s (f j) y) ≤ mass p s)) (sum_nonneg fun x _ => hp x)
      have zz : (∑ x ∈ s,cost j x)=0 := sum_eq_zero fun x hx => by simp [cost,zv x hx]
      simp only [D,TreeNodes.zero_score p hp ρ _ zero,fun y => TreeNodes.zero_score p hp ρ _ (zc y),
        sum_const_zero,zz,sub_zero,le_rfl]
  have total := BlockRecovery.sum_questions D leaf n V f cost node univ (fun x _ y _ => inj x y)
  have norm : mass p univ=1 := hs
  have wh : weightedEntropy p univ=shannon p := by simp [weightedEntropy,norm,shannon]
  simp only [D,score,norm,one_mul,posterior_univ p hp ρ hs,wh] at total
  linarith only [total]

end Nonadditivity.GlobalRecovery
