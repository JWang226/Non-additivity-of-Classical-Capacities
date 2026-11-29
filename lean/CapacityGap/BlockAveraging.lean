import CapacityGap.RegularMasks

/-! Each channel use has its original one-block mask law inside arbitrarily
many uses. This computes the expected fraction of exceptional blocks. -/
noncomputable section
namespace Nonadditivity.BlockAveraging
open Finset MaskDerivative RegularMasks
variable {n m : ℕ}

def rows {A : Type*} (n m : ℕ) : (Fin (n*m) → A) ≃ (Fin n → Fin m → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry (Fin n) (Fin m) A)

theorem rows_apply {A : Type*} (b : Fin (n*m) → A) (j : Fin n) (i : Fin m) :
    rows n m b j i = b (finProdFinEquiv (j,i)) := rfl

theorem product_rows (v : ℝ) (b : Fin (n*m) → Bool) :
    (∏ i,bit v (b i)) = ∏ j,∏ i,bit v (rows n m b j i) := by
  calc
    _ = ∏ x : Fin n × Fin m, bit v (b (finProdFinEquiv x)) := (finProdFinEquiv.prod_comp _).symm
    _ = _ := Fintype.prod_prod_type _

theorem one_factor {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (j : I) (w : A → ℝ) (hw : ∑ a,w a=1) (f : A → ℝ) :
    (∑ x : I → A,(∏ i,w (x i))*f (x j)) = ∑ a,w a*f a := by
  let g (i : I) (a : A) := w a*(if i=j then f a else 1)
  have eq (x : I → A) : (∏ i,w (x i))*f (x j) = ∏ i,g i (x i) := by
    simp only [g,Finset.prod_mul_distrib]
    simp
  simp_rw [eq]
  rw [← Fintype.prod_sum]
  have other (i : I) (h : i≠j) : ∑ a,g i a = 1 := by simp [g,h,hw]
  rw [Finset.prod_eq_single j (fun i _ h => other i h) (by simp)]
  simp [g]

theorem marginal (f : (Fin m → Bool) → ℝ) (j : Fin n) (v : ℝ) :
    mean (fun b => f (rows n m b j)) v=mean f v := by
  change (∑ b,(∏ i,bit v (b i))*f (rows n m b j))=_
  simp_rw [product_rows (n:=n) (m:=m)]
  let w (a : Fin m → Bool) := ∏ i,bit v (a i)
  change (∑ b,(∏ i,w (rows n m b i))*f (rows n m b j))=_
  rw [(rows n m).sum_comp (fun x => (∏ i,w (x i))*f (x j))]
  exact one_factor j w (MaskCounts.normalized v) f

theorem joint_marginal (f : (Fin m → Bool) → (Fin m → Bool) → ℝ) (j : Fin n) (l t : ℝ) :
    joint l t (fun b c => f (rows n m b j) (rows n m c j)) = joint l t f := by
  have inner (b : Fin (n*m) → Bool) := marginal (f (rows n m b j)) j t
  unfold joint
  simp_rw [inner]
  exact marginal (fun b => mean (f b) t) j l

/-- One-block exceptional probability controls the expected count for any
blocklength, even when many blocks of a particular mask are exceptional. -/
theorem exceptional_count (bad : (Fin m → Bool) → (Fin m → Bool) → ℝ) (l t ε : ℝ)
    (h : joint l t bad≤ε) :
    joint l t (fun b c => ∑ j : Fin n,bad (rows n m b j) (rows n m c j)) ≤ (n:ℝ)*ε := by
  have commute {I : Type} [Fintype I] {k : ℕ} (v : ℝ) (f : I → (Fin k → Bool) → ℝ) :
      mean (fun b => ∑ i,f i b) v = ∑ i,mean (f i) v := by
    simp only [mean,Finset.mul_sum]; rw [sum_comm]
  have eq : joint l t (fun b c => ∑ j : Fin n,bad (rows n m b j) (rows n m c j)) =
      ∑ j : Fin n,joint l t (fun b c => bad (rows n m b j) (rows n m c j)) := by
    unfold joint
    have inner (b : Fin (n*m) → Bool) := commute t (fun j c => bad (rows n m b j) (rows n m c j))
    simp_rw [inner]
    exact commute l (fun j b => mean (fun c => bad (rows n m b j) (rows n m c j)) t)
  rw [eq]
  simp only [joint_marginal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end Nonadditivity.BlockAveraging
