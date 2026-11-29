import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Deterministic induction for the adaptive linear questions of Lemma 11.
At a parity node choose a high-entropy row of minimum posterior error. The
affine dimension drops on every fiber, so the error allowance can be charged
to original words without controlling posteriors separately on each path. -/
noncomputable section
namespace Nonadditivity.TreeBudget
open Finset

variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq V]

def rank (s : Finset V) := Module.finrank K (vectorSpan K (s : Set V))

def fiber (s : Finset V) (A : V →ₗ[K] K) (k : K) := s.filter fun x => A x = k

omit [Fintype K] [DecidableEq V] in
theorem rank_fiber_lt (s : Finset V) (A : V →ₗ[K] K)
    {x z : V} (hx : x ∈ s) (hz : z ∈ s) (h : A x ≠ A z) (k : K) :
    rank (K := K) (fiber s A k) < rank (K := K) s := by
  let t := fiber s A k
  have ht : (t : Set V) ⊆ (s : Set V) := fun _ hh => (mem_filter.mp hh).1
  have zero : vectorSpan K (t : Set V) ≤ LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change A (a-b) = 0
    rw [map_sub,(mem_filter.mp ha).2,(mem_filter.mp hb).2,sub_self]
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne (vectorSpan_mono K ht)
  intro eq
  have xy := vsub_mem_vectorSpan (k := K) (s := (s : Set V)) hx hz
  rw [← eq] at xy
  exact h (sub_eq_zero.mp ((map_sub A x z).symm.trans (zero xy)))

def mass (w : V → ℝ) (s : Finset V) := ∑ x ∈ s, w x

omit [FiniteDimensional K V] [DecidableEq V] in
theorem mass_fibers (w : V → ℝ) (s : Finset V) (A : V →ₗ[K] K) :
    (∑ k, mass w (fiber s A k)) = mass w s := by
  unfold mass fiber
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- Given the local inequality on each chosen question, the same global
budget holds for every word law. The first branch is a heavy-atom question.
The second is a nonconstant linear question; its node error is bounded by
the total weighted row error times the selection factor. -/
theorem tree_bound (w err : V → ℝ) (hw : ∀ x, 0 ≤ w x) (he : ∀ x, 0 ≤ err x)
    (D : Finset V → ℝ) (C A B H : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (leaf : ∀ s, s.card ≤ 1 → 0 ≤ D s)
    (question : ∀ s, 1 < s.card →
      (∃ x ∈ s, H * mass w s ≤ C * w x ∧ D (s.erase x) - H * mass w s ≤ D s) ∨
      (∃ f : V →ₗ[K] K, (∃ x ∈ s, ∃ z ∈ s, f x ≠ f z) ∧
        (∑ k, D (fiber s f k)) - (A*mass w s + B*mass err s) ≤ D s)) (s : Finset V) :
    -C*mass w s - (rank (K := K) s : ℝ) * (A*mass w s + B*mass err s) ≤ D s := by
  let g (t : Finset V) := A*mass w t + B*mass err t
  have hg (t) : 0 ≤ g t := add_nonneg (mul_nonneg hA (sum_nonneg fun x _ => hw x))
    (mul_nonneg hB (sum_nonneg fun x _ => he x))
  change -C*mass w s - (rank (K := K) s : ℝ)*g s ≤ D s
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases small : s.card ≤ 1
  · have mg : 0 ≤ mass w s := sum_nonneg fun x _ => hw x
    have rg := mul_nonneg (Nat.cast_nonneg (rank (K := K) s) : (0:ℝ) ≤ _) (hg s)
    nlinarith only [leaf s small, rg, mul_nonneg hC mg]
  rcases question s (lt_of_not_ge small) with ⟨x,hx,hheavy,hs⟩ | ⟨f,⟨x,hx,z,hz,hxz⟩,hs⟩
  · have ih' := ih _ (erase_ssubset hx)
    have dm (a : V → ℝ) : mass a (s.erase x) + a x = mass a s :=
      Finset.sum_erase_add _ _ hx
    have gr : g (s.erase x) ≤ g s := by
      dsimp [g]
      gcongr <;> first | linarith only [dm w, hw x] | linarith only [dm err, he x]
    have rr : rank (K := K) (s.erase x) ≤ rank (K := K) s :=
      Submodule.finrank_mono (vectorSpan_mono K (show (↑(s.erase x) : Set V) ⊆ ↑s from fun _ h => (mem_erase.mp h).2))
    have pay := mul_le_mul (Nat.cast_le.mpr rr : (rank (K := K) (s.erase x):ℝ) ≤ _) gr (hg _) (Nat.cast_nonneg _)
    nlinarith only [ih', congrArg (C * ·) (dm w), hheavy, hs, pay]
  · have step (k : K) : -C*mass w (fiber s f k) - ((rank (K := K) s:ℝ)-1)*g (fiber s f k)
        ≤ D (fiber s f k) := by
      have hl := rank_fiber_lt s f hx hz hxz k
      have ss : fiber s f k ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
        intro eq
        exact (ne_of_lt hl) (congrArg (rank (K := K)) eq)
      have pay := mul_le_mul_of_nonneg_right
        (show (rank (K := K) (fiber s f k):ℝ) ≤ (rank (K := K) s:ℝ)-1 from
          (le_sub_iff_add_le).mpr (by exact_mod_cast hl)) (hg (fiber s f k))
      linarith only [ih _ ss,pay]
    have total := sum_le_sum (s := univ) (fun k _ => step k)
    have cost : ∑ k, g (fiber s f k) = g s := by
      simp only [g,Finset.sum_add_distrib, ← Finset.mul_sum,mass_fibers]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, mass_fibers, cost] at total
    change (∑ k, D (fiber s f k)) - g s ≤ D s at hs
    nlinarith only [hs,total]

end Nonadditivity.TreeBudget
