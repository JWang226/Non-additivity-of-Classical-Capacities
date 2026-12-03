import CapacityGap.SMRowTranscript
import CapacityGap.SMUniformRowsQuantum

/-! Entropy of the complete answer transcript, conditional on the row tuple. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {q p B : ℕ}

/-- For a uniform word on a nonempty support, the average transcript entropy
over the q^ℓ ordered row tuples is H(Y_R | R). -/
theorem transcript_entropy_lower (hp : 1 < p) (hq : 0 < q) (hB : 0 < B)
    (cardY : Fintype.card Y = p) (f : Fin q → X → Y) (recovers : NonadditiveList.Recovers f p B)
    (s : Finset X) (hs : s.Nonempty) (ℓ : ℕ) (depth : ∀ j<ℓ,p^j*B*p ≤ s.card) :
    (828/1000:ℝ)*(1-100/(p:ℝ))*(ℓ:ℝ)*Real.log p ≤
      (∑ r : Fin ℓ → Fin q,shannon (prob (fun _ : X => (1:ℝ)) s (answers f r))) / (q:ℝ)^ℓ := by
  classical
  let C := (828/1000:ℝ)*Real.log p
  let w := fun _ : X => (1:ℝ)
  let H := weightedEntropy w
  have hw (u : Finset X) : TreeBudget.mass w u = u.card := by simp [TreeBudget.mass,w]
  have cpos : 0 ≤ C := mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hp.le))
  have qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have ppos : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hp)
  have one (u : Finset X) :
      (∑ _x ∈ u,(C - (0:ℝ))) - C*(100*(B:ℝ)) ≤ H u - freshRow f H u := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · have z : H ∅ = 0 := by simp [H,weightedEntropy,hw]
      change _ ≤ H ∅ - (∑ i,∑ y,H (cell ∅ (f i) y))/q
      simp only [sum_empty,cell,filter_empty,z,sum_const_zero,zero_div,sub_zero,zero_sub]
      exact neg_nonpos.mpr (by positivity)
    have hu' : 0<TreeBudget.mass w u := by rw [hw]; exact Nat.cast_pos.mpr hu.card_pos
    have book (i : Fin q) : H u - (∑ y,H (cell u (f i) y)) =
        TreeBudget.mass w u * shannon (prob w u (f i)) := entropy_chain w u (f i) hu'
    have chain := Finset.sum_congr (s₁ := univ) rfl fun i _ => book i
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hw] at chain
    have fibers := fiber_entropy hp hB recovers u
    change C*q*((u.card:ℝ)-100*B) ≤ (u.card:ℝ)*∑ i,shannon (prob w u (f i)) at fibers
    change _ ≤ H u - (∑ i,∑ y,H (cell u (f i) y))/q
    apply (mul_le_mul_iff_of_pos_right qpos).mp
    simp only [sub_mul,div_mul_cancel₀ _ qpos.ne']
    simp only [sub_zero,sum_const,nsmul_eq_mul]
    linarith only [chain,fibers]
  have small (j : ℕ) (hj : j < ℓ) :
      (Fintype.card Y:ℝ)^j*(C*(100*B)) ≤ (C-C*(1-100/(p:ℝ)))*s.card := by
    have bound : (p:ℝ)^j*B*p ≤ s.card := by exact_mod_cast depth j hj
    have scaled := mul_le_mul_of_nonneg_left bound cpos
    rw [cardY]
    apply (mul_le_mul_iff_of_pos_right ppos).mp
    field_simp
    nlinarith only [scaled]
  have raw := independent_rows_difference f hq H (fun _ => 0) C (C*(100*(B:ℝ))) one s ℓ (C*(1-100/(p:ℝ))) small
  have positive : 0 < TreeBudget.mass w s := by rw [hw]; exact Nat.cast_pos.mpr hs.card_pos
  have transcript (r : Fin ℓ → Fin q) (a : Fin ℓ → Y) :
      cell s (answers f r) a = transcriptFiber f s r a := by
    ext x
    simp [cell,answers,transcriptFiber,funext_iff]
  have chain (r : Fin ℓ → Fin q) : H s - (∑ a,H (cell s (answers f r) a)) =
    TreeBudget.mass w s * shannon (prob w s (answers f r)) := entropy_chain w s (answers f r) positive
  have sumChain := Finset.sum_congr (s₁ := univ) rfl fun r _ => chain r
  simp only [transcript,sum_sub_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,hw,←mul_sum] at sumChain
  rw [freshRow_transcripts] at raw
  simp only [sum_const_zero,sub_zero] at raw
  apply (le_div_iff₀ (pow_pos qpos ℓ)).mpr
  apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hs.card_pos : 0<(s.card:ℝ))).mp
  have h := (le_div_iff₀ (pow_pos qpos ℓ)).mp (by rw [neg_div]; linarith only [raw] :
    -(∑ r : Fin ℓ → Fin q, ∑ a : Fin ℓ → Y,H (transcriptFiber f s r a)) / (q:ℝ)^ℓ ≥
    (ℓ:ℝ)*((s.card:ℝ)*(C*(1-100/(p:ℝ)))) - H s)
  dsimp [C] at h
  linarith only [h,sumChain]

end Nonadditivity.SMUniformRows
