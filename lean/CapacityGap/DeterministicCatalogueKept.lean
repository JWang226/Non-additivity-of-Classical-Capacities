import CapacityGap.DeterministicCatalogueFrames

/-! Extracting the fixed-width passing part of the ordered list. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open DeterministicFrequency
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

private theorem uniform_list {h : ℕ} {P : WeylBlock p → Prop} (xs : List (WeylBlock p))
    (hu : ∀ a ∈ xs, a.half = h ∧ P a) :
    ∃ (n : ℕ) (A : Fin n → Form (ZMod p) (2*h)),
      xs = List.ofFn (fun j => ⟨h,A j⟩) ∧ ∀ j, P ⟨h,A j⟩ := by
  induction xs with
  | nil => exact ⟨0, Fin.elim0, rfl, fun j => j.elim0⟩
  | cons a xs ih =>
    obtain ⟨t,A⟩ := a
    obtain ⟨ht,ok⟩ := hu ⟨t,A⟩ List.mem_cons_self
    change t = h at ht
    subst t
    obtain ⟨n,T,he,ok'⟩ := ih (fun x hx => hu _ (List.mem_cons_of_mem _ hx))
    refine ⟨n+1, Fin.cons A T, ?_, Fin.cases ok (fun j => ok' j)⟩
    rw [List.ofFn_succ, he]
    rfl

private theorem sum_partition (xs : List (WeylBlock p)) (bad : WeylBlock p → Bool) :
    ((xs.filter (fun a => !bad a)).map WeylBlock.size).sum +
      ((xs.filter bad).map WeylBlock.size).sum = (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases he : bad a <;> simp [he] <;> omega

theorem kept_presentation (H : ℕ) (wide : 1 < halfWidth p H) (α l : ℝ) :
    let h := halfWidth p H
    let kept := (orderedBlocks p H).filter (fun a => !blockBad α l a)
    ∃ (n : ℕ) (A : Fin n → Form (ZMod p) (2*h)),
      kept = List.ofFn (fun j => ⟨h,A j⟩) ∧
      (∀ j, Passes α l (upper p (A j))) ∧ n*(2*h) = G p H α l := by
  intro h kept
  have uniform (a : WeylBlock p) (ha : a ∈ kept) : a.half = h ∧ Passes α l (upper p a.form) := by
    refine ⟨?_, kept_blocks_pass H α l ha⟩
    have mem := (List.mem_filter.mp ha).1
    have pass := (List.mem_filter.mp ha).2
    simp only [orderedBlocks, List.mem_append, List.mem_flatten, List.mem_replicate] at mem
    rcases mem with ⟨s,⟨_,rfl⟩,hs⟩ | ⟨_,rfl⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      rfl
    · simp [blockBad] at pass
  obtain ⟨n,A,he,ok⟩ := uniform_list kept uniform
  refine ⟨n,A,he,ok,?_⟩
  have count := sum_partition (orderedBlocks p H) (blockBad α l)
  rw [filtered_size H wide α l, ordered_size] at count
  change (kept.map WeylBlock.size).sum + _ = _ at count
  rw [he] at count
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, WeylBlock.size, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at count
  have all := coordinates_partition p H α l
  omega


/-- The good subproduct is nonempty throughout the claimed dimension range. -/
theorem good_positive {H : ℕ} (big : 10^8 ≤ Real.log (p:ℝ)) (hm : thresholdSize p ≤ 2*H)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    0 < G p H α l := by
  have hp := (Fact.out : p.Prime).pos
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have huge : (10:ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos pp]
  have per : 0 < period p (p^4096) := by
    have hc := count_lower p (by exact_mod_cast (show (3:ℝ) ≤ p by linarith only [huge])) (p^4096)
    exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hp _)) ((pow_pos (by decide : 0<2) _).trans_le hc)
  have hM : 0 < 2*H := (pow_pos per 2).trans_le hm
  have count := explicit_exceptional_fraction big hm ha hl
  by_contra! empty
  have eq := coordinates_partition p H α l
  have eall : E p H α l = 2*H := by omega
  rw [eall, div_self (by exact_mod_cast hM.ne')] at count
  have hbig := (le_div_iff₀ (pow_pos pp 2048)).mp count
  have hpow : (p:ℝ) ≤ (p:ℝ)^2048 := le_self_pow₀ (by linarith) (by decide)
  linarith only [huge, hbig, hpow]

end Nonadditivity.DeterministicCatalogue
