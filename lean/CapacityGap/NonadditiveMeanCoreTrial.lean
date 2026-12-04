import CapacityGap.NonadditiveMeanCore
import CapacityGap.TrialBounds
import CapacityGap.QueryAccounting

/-! The finite-block entropy and divergence bounds charge the expected cost
of the original completed mask. Every estimate uses that same mask. -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask QueryAccounting
open scoped Classical
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

private theorem mean_sub (f g : Mask → ℝ) (l : ℝ) :
    mean (fun b => f b - g b) l = mean f l - mean g l := by
  simp only [mean, mul_sub, sum_sub_distrib]

/-- The completed mask has its original mean size plus the expected cost. -/
theorem mean_card (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b) (l : ℝ) :
    mean (fun b => ((C b).card : ℝ)) l = m*l + mean (added C) l := by
  have eq (b : Mask) : ((C b).card : ℝ) = count b + added C b := by
    rw [count_eq_card]
    change ((C b).card : ℝ) = ((sites b).card : ℝ) + (((C b).card-(sites b).card : ℕ) : ℝ)
    rw [Nat.cast_sub (card_le_card (inc b))]
    ring
  rw [show (fun b => ((C b).card : ℝ)) = (fun b => count b + added C b) from funext eq]
  simp only [mean, mul_add, sum_add_distrib]
  rw [← first l]
  rfl

private theorem point_cost (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b) (b c : Mask) :
    let e := deficit P ρ (joinMask (bits (C b)) c) - deficit P ρ (joinMask b c)
    0 ≤ e ∧ e ≤ added C b * Real.log p := by
  -- Specialize the one-mask entropy estimate to a rule supported only at b.
  let atMask (a : Mask) := if a = b then C b else sites a
  have sub (a : Mask) : sites a ⊆ atMask a := by
    by_cases h : a=b
    · subst a; simpa only [atMask, if_true] using inc b
    · simp [atMask, h]
  have bound (a : Mask) : (atMask a).card-(sites a).card ≤ (C b).card-(sites b).card := by
    by_cases h : a=b
    · subst a; simp [atMask]
    · simp [atMask, h]
  simpa only [atMask, if_true, added, Collision.trueSites, sites] using
    PhysicalSprinkling.cost P ρ atMask sub _ bound b c

/-- The discrepancy in the two sprinkled expectations is at most the
one-use alphabet cost times the expected number of completion sites. -/
theorem coupling_mean (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b)
    (l s : ℝ) (hl : l ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    let f := deficit P ρ
    let gap := sprinkled f (fun b => bits (C b)) l s - mean f (l+(1-l)*s)
    0 ≤ gap ∧ gap ≤ mean (added C) l * Real.log p := by
  intro f gap
  let diff (b c : Mask) := f (joinMask (bits (C b)) c) - f (joinMask b c)
  have eq : gap = mean (fun b => mean (diff b) s) l := by
    dsimp only [gap, sprinkled, diff]
    rw [← mean_union]
    simp only [mean_sub]
    rfl
  have inner (b : Mask) : 0 ≤ mean (diff b) s ∧ mean (diff b) s ≤ Real.log p * added C b := by
    constructor
    · rw [← TrialBounds.mean_const (N := m) s 0]
      exact mean_mono hs fun c => (point_cost P ρ C inc b c).1
    · rw [← TrialBounds.mean_const (N := m) s (Real.log p * added C b)]
      exact mean_mono hs fun c => ((point_cost P ρ C inc b c).2).trans_eq (mul_comm _ _)
  rw [eq, mul_comm (mean _ _), ← TrialBounds.mean_scale]
  constructor
  · rw [← TrialBounds.mean_const (N := m) l 0]
    exact mean_mono hl fun b => (inner b).1
  · exact mean_mono hl fun b => (inner b).2

theorem core_bound_mean (l θ L D δ : ℝ) (hl : l ∈ Set.Icc 0 1) (hL : 0 ≤ L)
    (C : Mask → Finset (Fin m)) (r : ℝ) (inc : ∀ b, sites b ⊆ C b)
    (cost : mean (added C) l ≤ r) (S f : Mask → ℝ)
    (balance : ∀ b, 2*S b ≤ ((C b).card : ℝ)*L - 2*f b)
    (contact : (m : ℝ)*(l*θ-D/2-δ) ≤ mean f l) :
    mean (fun b => 2*S b) l ≤ (m : ℝ)*(l*(L-2*θ)+D+2*δ)+r*L := by
  have avg := mean_mono hl fun b => (balance b).trans_eq
    (show (C b).card*L-2*f b = L*(C b).card-2*f b by ring)
  rw [mean_sub, TrialBounds.mean_scale, TrialBounds.mean_scale, mean_card C inc l] at avg
  simp only [TrialBounds.mean_scale] at avg ⊢
  nlinarith only [avg, contact, mul_le_mul_of_nonneg_left cost hL]

theorem mass_lower_mean (C : Mask → Finset (Fin m)) (r l t : ℝ) (inc : ∀ b, sites b ⊆ C b)
    (cost : mean (added C) l ≤ r) (ht : t ≤ 1) :
    (1-t)*((m : ℝ)*(1-l)-r) ≤ average C l t (fun _ _ _ => 1) := by
  rw [thinning C l t (fun _ _ => 1)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
  have eq (b : Mask) : (∑ i, if i∈C b then 0 else (1:ℝ)) = (m:ℝ)-(C b).card := by
    have c := Finset.card_add_card_compl (C b)
    simp only [Fintype.card_fin] at c
    calc
      _ = ∑ i, if i∈(C b)ᶜ then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈C b <;> simp [hi]
      _ = ((C b)ᶜ.card : ℝ) := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
      _ = _ := by exact sub_eq_of_eq_add (by exact_mod_cast c.symm.trans (Nat.add_comm _ _)) |>.symm
  simp_rw [eq]
  rw [mean_sub, TrialBounds.mean_const, mean_card C inc l]
  linarith

end Nonadditivity.NonadditiveMeanCore
