import CapacityGap.SMUniformRowsSampling

noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}

/-- The answer tuple to one specified (possibly repeating) list of rows. -/
def answers (f : Fin q → X → Y) {ℓ : ℕ} (r : Fin ℓ → Fin q) (x : X) : Fin ℓ → Y :=
  fun j => f (r j) x

/-- Words consistent with all answers to the specified tuple of rows. -/
def transcriptFiber (f : Fin q → X → Y) {ℓ : ℕ} (s : Finset X)
    (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) : Finset X :=
  s.filter fun x => ∀ j, f (r j) x = a j

private theorem tuples {Z : Type*} [Fintype Z] {ℓ : ℕ} (u : (Fin (ℓ+1) → Z) → ℝ) :
    (∑ r,u r) = ∑ i,∑ t : Fin ℓ → Z,u (Fin.cons i t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (ℓ+1) => Z)).sum_comp u,Fintype.sum_prod_type]
  rfl

/-- An iteration of the fresh-row operator is exactly the uniform product
measure on ordered row samples with replacement. Answer cells are summed
inside each fixed row tuple. The observable carries its own cell weight. -/
theorem freshRow_transcripts (f : Fin q → X → Y) (ℓ : ℕ) (u : Finset X → ℝ) (s : Finset X) :
    (freshRow f ^ ℓ) u s =
      (∑ r : Fin ℓ → Fin q,∑ a : Fin ℓ → Y,u (transcriptFiber f s r a)) / (q:ℝ)^ℓ := by
  induction ℓ generalizing s with
  | zero => simp [transcriptFiber]
  | succ ℓ ih =>
    rw [pow_succ',Module.End.mul_apply]
    change (∑ i,∑ y,(freshRow f ^ ℓ) u (cell s (f i) y)) / q = _
    simp_rw [ih]
    have fiber (i) (r : Fin ℓ → Fin q) (y) (a : Fin ℓ → Y) :
        transcriptFiber f s (Fin.cons i r) (Fin.cons y a) =
          transcriptFiber f (cell s (f i) y) r a := by
      ext x
      simp only [transcriptFiber,cell,mem_filter,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      tauto
    rw [tuples (fun r => ∑ a,u (transcriptFiber f s r a))]
    simp_rw [tuples (fun a => u (transcriptFiber f s (Fin.cons _ _) a)),fiber]
    simp only [← sum_div,div_div,pow_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s:=univ) (t:=univ)]

end Nonadditivity.SMUniformRows
