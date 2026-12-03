import CapacityGap.SMUniformRowsConditional
import CapacityGap.SMRowTranscript

/-! Strong subadditivity on entire row transcripts, with the same physical
register Z at every position. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Entropy Finset PosteriorEntropy
open scoped Classical

variable {X Y d : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype d] [DecidableEq d] [Nonempty d] {q : ℕ}

private def conditionalWord (ρ : X → DensityMatrix d) (s : Finset X) : ℝ :=
  weightedEntropy (fun _ => 1) s - fiberInformation ρ s

private theorem conditional_drop (f : X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :
    rowConditional f ρ s = conditionalWord ρ s - ∑ y, conditionalWord ρ (cell s f y) := by
  rw [rowConditional_eq]
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [conditionalWord,weightedEntropy,TreeBudget.mass,fiberInformation,cell]
  have h : 0 < TreeBudget.mass (fun _ => (1:ℝ)) s := by
    simpa [TreeBudget.mass] using hs.card_pos
  have hc := entropy_chain (fun _ => 1) s f h
  have count : TreeBudget.mass (fun _ => (1:ℝ)) s = s.card := by simp [TreeBudget.mass]
  rw [count] at hc
  simp only [conditionalWord,Finset.sum_sub_distrib]
  linarith only [hc]

private def meanConditional (f : Fin q → X → Y) (ρ : X → DensityMatrix d) (s : Finset X) :=
  (∑ i, rowConditional (f i) ρ s) / (q:ℝ)

private theorem mean_drop (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d) :
    freshRow f (conditionalWord ρ) = conditionalWord ρ - meanConditional f ρ := by
  ext s
  change (∑ i,∑ y,conditionalWord ρ (cell s (f i) y)) / q =
    conditionalWord ρ s - (∑ i, rowConditional (f i) ρ s)/q
  simp only [conditional_drop,Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,sub_div]
  field_simp [show (q:ℝ)≠0 by exact_mod_cast hq.ne']
  ring

private theorem mean_ssa (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d) :
    freshRow f (meanConditional f ρ) ≤ meanConditional f ρ := by
  intro s
  change (∑ i,∑ y,(∑ k,rowConditional (f k) ρ (cell s (f i) y))/q) /q ≤ (∑ k,rowConditional (f k) ρ s)/q
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [← Finset.sum_div]
  apply (div_le_iff₀ (show (0:ℝ)<q by exact_mod_cast hq)).mpr
  calc
    _ ≤ ∑ _ : Fin q, ∑ k,rowConditional (f k) ρ s := by
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun k _ => conditional_split (f k) (f i) ρ s
    _ = _ := by simp [mul_comm]

/-- H(Y_R|Z,R) times the word count, with R sampled uniformly with
replacement, is at most ℓ times the uniform mean one-row conditional entropy.
Each conditional entropy in this inequality is evaluated on a cq matrix. -/
theorem transcript_conditional_le (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d)
    (s : Finset X) (ℓ : ℕ) :
    (∑ r : Fin ℓ → Fin q, rowConditional (fun x j => f (r j) x) ρ s)/(q:ℝ)^ℓ ≤
      (ℓ:ℝ)*((∑ i,rowConditional (f i) ρ s)/q) := by
  let P := conditionalWord ρ
  let C := meanConditional f ρ
  have ssa : freshRow f C ≤ C := mean_ssa f hq ρ
  have monotone (j : ℕ) : (freshRow f ^ j) C ≤ C := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [pow_succ']; exact (freshRow_mono f ih).trans ssa
  have telescope (j : ℕ) : P s - (freshRow f ^ j) P s ≤ (j:ℝ)*C s := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Module.End.mul_apply,show freshRow f P = P-C from mean_drop f hq ρ,
        map_sub,Pi.sub_apply,Nat.cast_succ,add_mul,one_mul]
      linarith only [ih,monotone j s]
  have fibers (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) :
      cell s (fun x j => f (r j) x) a = transcriptFiber f s r a := by
    ext x
    simp only [cell,transcriptFiber,Finset.mem_filter,funext_iff]
  have total : (∑ r : Fin ℓ → Fin q,rowConditional (fun x j => f (r j) x) ρ s) =
      ∑ r : Fin ℓ → Fin q,(P s - ∑ a,P (transcriptFiber f s r a)) := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [conditional_drop,fibers,P]
  rw [total,Finset.sum_sub_distrib,sub_div, ← freshRow_transcripts]
  simpa [hq.ne',Fintype.card_fun,P,C] using telescope ℓ

/-- Information about the deterministic transcript is bounded by information
about its underlying word. The difference is the conditional Holevo
information remaining inside the answer fibers. -/
theorem transcript_information (f : Fin q → X → Y) (hq : 0 < q) (ρ : X → DensityMatrix d)
    [Fintype X] [DecidableEq X] (s : Finset X) (ℓ : ℕ) :
    s.card * ((∑ r : Fin ℓ → Fin q, shannon (prob (fun _ => 1) s (fun x j => f (r j) x)))/(q:ℝ)^ℓ)
    - ((∑ r : Fin ℓ → Fin q, rowConditional (fun x j => f (r j) x) ρ s)/(q:ℝ)^ℓ)
      ≤ fiberInformation ρ s := by
  let g (r : Fin ℓ → Fin q) (x : X) (j : Fin ℓ) := f (r j) x
  have access (r : Fin ℓ → Fin q) :
      s.card * shannon (prob (fun _ => 1) s (g r)) - rowConditional (g r) ρ s ≤ fiberInformation ρ s := by
    rw [rowConditional_eq]
    linarith only [Finset.sum_nonneg (s:=univ) (fun a _ => fiberInformation_nonneg ρ (cell s (g r) a))]
  have total := Finset.sum_le_sum (s:=univ) (fun r _ => access r)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at total
  change s.card * ((∑ r, shannon (prob (fun _ => 1) s (g r)))/(q:ℝ)^ℓ)
    - (∑ r,rowConditional (g r) ρ s)/(q:ℝ)^ℓ ≤ _
  rw [← mul_div_assoc,← sub_div]
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hq : (0:ℝ)<q) _)).mpr
    (by simpa [mul_comm] using total)

end Nonadditivity.SMUniformRows
