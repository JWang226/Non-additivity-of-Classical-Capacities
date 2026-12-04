import CapacityGap.CurrentWeightedForm
import CapacityGap.SMUniformRowsQuantum

/-! The product-likelihood recovery estimate applied to the true posterior row laws. -/
noncomputable section
namespace Nonadditivity.SMUniformRows
open Finset Entropy PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {q p B : ℕ}

/-- Except for at most B words, the sum of the row surprisals exceeds
q times the threshold. Summing over the fiber gives its mean row entropy. -/
theorem weighted_fiber_entropy (big : 336 ≤ Real.log p) (hp : 0 < p)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B) (u : Finset X) :
    (0.93*Real.log p-Real.log 2) * q * ((u.card:ℝ)-B) ≤
      (u.card:ℝ) * ∑ i, shannon (prob (fun _ => 1) u (f i)) := by
  classical
  let C := 0.93*Real.log p-Real.log 2
  have cpos : 0 ≤ C := by dsimp [C]; linarith only [big,Real.log_two_lt_d9]
  rcases u.eq_empty_or_nonempty with rfl | hu
  · simp only [card_empty,Nat.cast_zero,zero_sub,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg cpos (Nat.cast_nonneg q)) (neg_nonpos.mpr (Nat.cast_nonneg B))
  let w := fun _ : X => (1:ℝ)
  let ν (i : Fin q) := prob w u (f i)
  have mass (s : Finset X) : TreeBudget.mass w s = s.card := by simp [w,TreeBudget.mass]
  have pos : 0 < TreeBudget.mass w u := by rw [mass]; exact_mod_cast hu.card_pos
  have νpos (i : Fin q) (y : Y) : 0 ≤ ν i y := prob_pos w (fun _ => zero_le_one) u (f i) y
  have total (i : Fin q) : ∑ y,ν i y = 1 := prob_sum w u (f i) pos
  have atword (x : X) (hx : x∈u) (i : Fin q) : 0 < ν i (f i x) := by
    apply div_pos _ pos
    rw [mass]
    exact_mod_cast card_pos.mpr (show (cell u (f i) (f i x)).Nonempty from ⟨x,by simp [cell,hx]⟩)
  let surprise (x : X) (i : Fin q) := -Real.log (ν i (f i x))
  have nonneg (x : X) (i : Fin q) : 0 ≤ surprise x i := by
    apply neg_nonneg.mpr (Real.log_nonpos (νpos _ _) _)
    rw [← total i]; exact single_le_sum (fun y _ => νpos i y) (mem_univ _)
  let likelihood (x : X) := ∏ i,ν i (f i x)
  let threshold := (2*(p:ℝ)^(-0.93:ℝ))^q
  let good := u.filter (fun x => ¬threshold ≤ likelihood x)
  have survivors : (u.card:ℝ) - B ≤ good.card := by
    have bad := (Finset.card_le_card (show u.filter (fun x => threshold ≤ likelihood x) ⊆
        univ.filter (fun x => threshold ≤ likelihood x) from fun x hx =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)).trans (recovers ν νpos total)
    have both := card_filter_add_card_filter_not (s:=u) (p:=fun x => threshold ≤ likelihood x)
    change _ + good.card = u.card at both
    exact_mod_cast (show (u.card:ℤ) - B ≤ good.card by omega)
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  have outside (x : X) (hx : x∈good) : C*q ≤ ∑ i,surprise x i := by
    obtain ⟨inx,small⟩ := mem_filter.mp hx
    have posProd := Finset.prod_pos (s:=univ) (fun i _ => atword x inx i)
    have logs := (Real.log_lt_log posProd (lt_of_not_ge small)).le
    change Real.log (∏ i,ν i (f i x)) ≤ Real.log ((2*(p:ℝ)^(-0.93:ℝ))^q) at logs
    rw [Real.log_prod (fun i _ => (atword x inx i).ne'),Real.log_pow,
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos pp _).ne',Real.log_rpow pp] at logs
    simp only [surprise,Finset.sum_neg_distrib,C]
    linarith only [logs]
  have row (i : Fin q) : (u.card:ℝ)*shannon (ν i) = ∑ x ∈ u,surprise x i := by
    rw [← cell_sum u (f i) (fun x => surprise x i)]
    simp only [shannon,mul_neg,mul_sum,← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    have remass := weighted_probability w u (f i) pos y
    rw [mass,mass] at remass
    change (u.card:ℝ)*ν i y = _ at remass
    calc
      _ = ((cell u (f i) y).card:ℝ)*(-Real.log (ν i y)) := by rw [← remass]; ring
      _ = _ := by
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl (fun x hx => by change _ = -Real.log (ν i (f i x)); rw [(mem_filter.mp hx).2])
  have all := Finset.sum_le_sum (s:=good) (fun x hx => outside x hx)
  simp only [sum_const,nsmul_eq_mul] at all
  have extend := Finset.sum_le_sum_of_subset_of_nonneg (s:=good) (t:=u) (f:=fun x => ∑ i, surprise x i) (filter_subset _ _)
    (fun x _ _ => Finset.sum_nonneg (fun i _ => nonneg x i))
  change C*q*((u.card:ℝ)-B) ≤ (u.card:ℝ)*∑ i, shannon (ν i)
  rw [Finset.mul_sum]; simp_rw [row]
  rw [Finset.sum_comm]
  linarith only [all,extend,mul_le_mul_of_nonneg_left survivors (mul_nonneg cpos (Nat.cast_nonneg q))]

end Nonadditivity.SMUniformRows
