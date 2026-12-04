import CapacityGap.CatalogueCurrentFrequency
import CapacityGap.CatalogueWideWidths
import CapacityGap.DeterministicCatalogueChannels

/-! Identify the good and exceptional coordinates in the fixed, unfiltered catalogue. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset DeterministicFrequency
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]

def currentBlockBad (α l : ℝ) (a : WeylBlock p) : Bool :=
  decide (a.half=1 ∨ ¬CurrentPasses α l (upper p a.form))

def currentExceptional (p H : ℕ) [Fact p.Prime] (α l : ℝ) : ℕ :=
  (univ.filter (fun i => ¬sitePasses p H (CurrentPasses α l) i)).card

def currentKept (p H : ℕ) [Fact p.Prime] (α l : ℝ) : ℕ :=
  (univ.filter (sitePasses p H (CurrentPasses α l))).card

theorem current_partition (p H : ℕ) [Fact p.Prime] (α l : ℝ) :
    currentKept p H α l + currentExceptional p H α l = 2*H := by
  simpa [currentKept,currentExceptional] using card_filter_add_card_filter_not (s:=univ)
    (sitePasses p H (CurrentPasses α l))

private theorem sum_block_weights (H : ℕ) (w : WeylBlock p → ℕ) :
    ((orderedBlocks p H).map w).sum =
      copies p H * ∑ k : Fin (count p (halfWidth p H)), w ⟨halfWidth p H,catalogue p _ k⟩ +
      paddingPairs p H * w ⟨1,paddingForm p⟩ := by
  simp [orderedBlocks, List.map_flatten, List.sum_flatten, List.sum_replicate, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

private theorem filtered_block_weights {α : Type*} (L : List α) (w : α → ℕ) (P : α → Bool) :
    ((L.filter P).map w).sum = (L.map (fun a => if P a then w a else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases ha : P a <;> simp [ha, ih]

/-- The factors removed in the product estimate carry exactly the exceptional
coordinate count obtained from the ambient matrix. -/
theorem current_filtered_size (H : ℕ) (wide : 1 < halfWidth p H) (α l : ℝ) :
    (((orderedBlocks p H).filter (currentBlockBad α l)).map WeylBlock.size).sum = currentExceptional p H α l := by
  let h := halfWidth p H
  have he := exceptional_sites p H (CurrentPasses α l)
  rw [currentExceptional, he, filtered_block_weights, sum_block_weights]
  have hn : h ≠ 1 := ne_of_gt wide
  change copies p H * (∑ k : Fin (count p h), if currentBlockBad α l ⟨h,catalogue p h k⟩ then 2*h else 0) +
    paddingPairs p H*(if currentBlockBad α l ⟨1,paddingForm p⟩ then 2*1 else 0) = _
  simp only [currentBlockBad, decide_eq_true_eq, hn, false_or, true_or, ↓reduceIte, Nat.mul_one]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [count_filtered_ranks p h (fun J => ¬CurrentPasses α l J)]
  dsimp only [h]
  simp only [Nat.cast_id]
  ring

private theorem uniform_wide_list {h : ℕ} {P : WeylBlock p → Prop} (xs : List (WeylBlock p))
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

private theorem sum_current_partition (xs : List (WeylBlock p)) (bad : WeylBlock p → Bool) :
    ((xs.filter (fun a => !bad a)).map WeylBlock.size).sum +
      ((xs.filter bad).map WeylBlock.size).sum = (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases he : bad a <;> simp [he] <;> omega

theorem current_presentation (H : ℕ) (wide : 1 < halfWidth p H) (α l : ℝ) :
    let h := halfWidth p H
    let kept := (orderedBlocks p H).filter (fun a => !currentBlockBad α l a)
    ∃ (n : ℕ) (A : Fin n → Form (ZMod p) (2*h)),
      kept = List.ofFn (fun j => ⟨h,A j⟩) ∧
      (∀ j, CurrentPasses α l (upper p (A j))) ∧ n*(2*h) = currentKept p H α l := by
  intro h kept
  have uniform (a : WeylBlock p) (ha : a ∈ kept) : a.half = h ∧ CurrentPasses α l (upper p a.form) := by
    refine ⟨?_, by
      have passing := (List.mem_filter.mp ha).2
      by_contra fail
      simp [currentBlockBad,fail] at passing⟩
    have mem := (List.mem_filter.mp ha).1
    have pass := (List.mem_filter.mp ha).2
    simp only [orderedBlocks, List.mem_append, List.mem_flatten, List.mem_replicate] at mem
    rcases mem with ⟨s,⟨_,rfl⟩,hs⟩ | ⟨_,rfl⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      rfl
    · simp [currentBlockBad] at pass
  obtain ⟨n,A,he,ok⟩ := uniform_wide_list kept uniform
  refine ⟨n,A,he,ok,?_⟩
  have count := sum_current_partition (orderedBlocks p H) (currentBlockBad α l)
  rw [current_filtered_size H wide α l, ordered_size] at count
  change (kept.map WeylBlock.size).sum + _ = _ at count
  rw [he] at count
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, WeylBlock.size, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at count
  have all := current_partition p H α l
  omega

/-- Select the same ordered schedule at either stated threshold. -/
theorem selected_current_width (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H) :
    2*sharpHalfWidth p ≤ 2*halfWidth p H := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  exact Nat.mul_le_mul_left 2 (width_eventually three size)

/-- Bad catalogue blocks and the tail together use at most 9/√b of the sites. -/
theorem current_exceptional_fraction (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    let b := 2*halfWidth p H
    0 < 2*H ∧ (currentExceptional p H α l:ℝ)/(2*H:ℕ) ≤ 9/Real.sqrt b := by
  intro b
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have three : 3 ≤ p := by exact_mod_cast (show 3 ≤ (p:ℝ) by linarith only [big,Real.log_le_sub_one_of_pos pp])
  have eligible := selected_current_width big size
  have wide : 400 ≤ b := (wide_width_scale big eligible).2.2
  have nonempty : 0 < halfWidth p H := by dsimp [b] at wide; omega
  have countPos : 0 < count p (halfWidth p H) := (pow_pos (by decide : 0<2) _).trans_le (count_lower p three _)
  have fit : b ≤ (2*H).sqrt := (Nat.le_mul_of_pos_right b countPos).trans (width_fits p H)
  have bpos : 0 < b := by omega
  have mpos := bpos.trans_le (fit.trans (Nat.sqrt_le_self _))
  have realPos : (0:ℝ) < (2*H:ℕ) := by exact_mod_cast mpos
  have rootPos : 0 < Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr bpos)
  have rest := exceptional_site_fraction p H three nonempty (CurrentPasses α l)
    (current_failure_fraction big wide (even_two_mul _) ha hl)
  refine ⟨mpos,rest.trans ?_⟩
  have rle : Real.sqrt (b:ℝ) ≤ (b:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    have one : 1 ≤ (b:ℝ) := by exact_mod_cast bpos
    constructor
    · positivity
    · nlinarith only [mul_nonneg (Nat.cast_nonneg b : (0:ℝ)≤b) (sub_nonneg.mpr one)]
  have countFit : Real.sqrt (b:ℝ) ≤ ((2*H).sqrt:ℝ) := rle.trans (by exact_mod_cast fit)
  have square : ((2*H).sqrt:ℝ)^2 ≤ (2*H:ℕ) := by exact_mod_cast Nat.sqrt_le' (2*H)
  have tail : ((2*H).sqrt:ℝ)/(2*H:ℕ) ≤ 1/Real.sqrt (b:ℝ) := by
    rw [div_le_div_iff₀ realPos rootPos,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left countFit (Nat.cast_nonneg (2*H).sqrt),square]
  change 8/Real.sqrt (b:ℝ) + _ ≤ 9/Real.sqrt (b:ℝ)
  linarith only [tail,show 9/Real.sqrt (b:ℝ)=8/Real.sqrt b+1/Real.sqrt b by ring]

theorem current_good_positive (big : 336 ≤ Real.log (p:ℝ)) (size : sharpThresholdSize p ≤ 2*H)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) : 0 < currentKept p H α l := by
  have ⟨mpos,h⟩ := current_exceptional_fraction big size ha hl
  have large := (wide_width_scale big (selected_current_width big size)).2.2
  have root : 20 ≤ Real.sqrt ((2*halfWidth p H:ℕ):ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast large)
  by_contra! empty
  have eq : currentExceptional p H α l = 2*H := by have := current_partition p H α l; omega
  rw [eq,div_self (by exact_mod_cast mpos.ne')] at h
  have bad := (le_div_iff₀ (by linarith only [root])).mp h
  linarith only [root,bad]

end Nonadditivity.DeterministicCatalogue
