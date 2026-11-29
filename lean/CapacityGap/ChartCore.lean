import CapacityGap.ListRecovery
import CapacityGap.AlternatingMatrix
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Nonsingularity of a uniformly chosen alternating form in even dimension. -/
noncomputable section
namespace Nonadditivity.ChartCore

open Finset RandomForm
open scoped Matrix Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem restrict_nondegenerate {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsAlt)
    {W : Submodule K V} (hW : IsCompl W (LinearMap.ker B)) :
    (B.domRestrict₁₂ W W).Nondegenerate := by
  have href : (B.domRestrict₁₂ W W).IsRefl :=
    fun x y => hB.isRefl (W.subtype x) (W.subtype y)
  rw [href.nondegenerate_iff_separatingLeft]
  intro ⟨x,hx⟩ hz
  simp only [Submodule.mk_eq_zero]
  have hu : ∀ y ∈ W, B x y = 0 := by simpa [Subtype.forall] using hz
  have hker : x ∈ LinearMap.ker B := by
    ext y
    obtain ⟨u,hu',v,hv,rfl⟩ : ∃ u ∈ W, ∃ v ∈ LinearMap.ker B, u+v=y := by
      rw [← Submodule.mem_sup, hW.sup_eq_top]
      exact Submodule.mem_top
    have hv0 : B v x = 0 := by rw [LinearMap.mem_ker.mp hv]; rfl
    have hv' := hB.isRefl v x hv0
    simp [hu u hu', hv']
  exact Submodule.disjoint_def.mp hW.disjoint x hx hker

/-- On an even-dimensional space over a field of odd characteristic, an
alternating form has even nullity. -/
theorem even_nullity {B : V →ₗ[K] V →ₗ[K] K} (hB : B.IsAlt)
    (h2 : (2:K) ≠ 0) (hV : Even (Module.finrank K V)) : Even (Module.finrank K (LinearMap.ker B)) := by
  classical
  obtain ⟨W,hW⟩ := (LinearMap.ker B).exists_isCompl
  let b := Module.finBasis K W
  let C := B.domRestrict₁₂ W W
  let A := LinearMap.toMatrix₂ b b C
  have hdet : A.det ≠ 0 := (LinearMap.nondegenerate_iff_det_ne_zero b).mp
    (restrict_nondegenerate hB hW.symm)
  have hsk : Aᵀ = -A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.neg_apply, LinearMap.toMatrix₂_apply]
    change B (b j).val (b i).val = -B (b i).val (b j).val
    exact (hB.neg _ _).symm
  have hdW : Even (Module.finrank K W) := by
    by_contra! hodd
    have ho := Nat.not_even_iff_odd.mp hodd
    have hd : A.det = -A.det := by
      calc
        A.det = Aᵀ.det := (Matrix.det_transpose A).symm
        _ = _ := by rw [hsk, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul]
    apply hdet
    have hz : 2*A.det = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hz).resolve_left h2
  have hd := Submodule.finrank_add_eq_of_isCompl hW
  obtain ⟨v,hv⟩ := hV
  obtain ⟨w,hw⟩ := hdW
  exact ⟨v-w, by omega⟩

/-- Evaluate all radical equations except at one chosen pivot. -/
private def response {m : ℕ} (x : Fin m → K) (j : Fin m) :
    (UpperPairs (Fin m) → K) →+ ({i : Fin m // i ≠ j} → K) where
  toFun J i := ∑ t, x t * matrix J t i.val
  map_zero' := by
    ext i
    simp [matrix]
  map_add' J H := by
    ext i
    change (∑ t, x t * matrix (J+H) t i.val) = _ + _
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rcases lt_trichotomy t i.val with h|h|h
    · simp [matrix,h,mul_add]
    · simp [matrix,h]
    · simp [matrix,h,h.not_gt,mul_add, neg_add_rev, mul_neg]
      ring

private theorem response_onto {m : ℕ} (x : Fin m → K) {j : Fin m} (hj : x j ≠ 0) :
    Function.Surjective (response x j) := by
  intro y
  let J (e : UpperPairs (Fin m)) : K :=
    if ha : e.val.1 = j then y ⟨e.val.2, fun hz => (ne_of_lt e.property) (ha.trans hz.symm)⟩ / x j
    else if e.val.2 = j then -(y ⟨e.val.1,ha⟩ / x j) else 0
  refine ⟨J, funext fun i => ?_⟩
  change ∑ t, x t * matrix J t i.val = y i
  rw [sum_eq_single j]
  · have he : matrix J j i.val = y i / x j := by
      rcases lt_or_gt_of_ne i.property with h|h <;> simp [matrix, J, h, h.not_gt, i.property]
    rw [he]
    field_simp
  · intro t _ ht
    have he : matrix J t i.val = 0 := by
      rcases lt_trichotomy t i.val with h|h|h <;> simp_all [matrix,J,i.property]
    rw [he,mul_zero]
  · simp

private theorem kernel_test {m : ℕ} (J : UpperPairs (Fin m) → K) {x : Fin m → K}
    (hx : x ∈ LinearMap.ker (matrix J).toBilin') (j : Fin m) : response x j J = 0 := by
  ext i
  have hh := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Pi.single i.val 1)
  simpa [response, Matrix.toBilin'_apply, Pi.single_apply, mul_ite] using hh

/-- Each nonzero vector is in the radical of at most a `p^(1-m)` fraction
of the uniformly sampled alternating forms. -/
theorem fixed_vector_probability [Fintype K] [DecidableEq K] {m : ℕ}
    (x : Fin m → K) (hx : x ≠ 0) :
    ((univ.filter (fun J : UpperPairs (Fin m) → K =>
      x ∈ LinearMap.ker (matrix J).toBilin')).card : ℝ) /
      Fintype.card (UpperPairs (Fin m) → K) ≤ 1 / (Fintype.card K : ℝ)^(m-1) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by simpa [funext_iff] using hx
  let Z := ({0} : Finset ({i : Fin m // i ≠ j} → K))
  have h := ListRecovery.fraction_preimage (response x j) (response_onto x hj) Z
  have hsub : univ.filter (fun J : UpperPairs (Fin m) → K => x ∈ LinearMap.ker (matrix J).toBilin') ⊆
      univ.filter (fun J => response x j J ∈ Z) := by
    intro J hJ
    simpa [Z] using kernel_test J (mem_filter.mp hJ).2 j
  have hc : Fintype.card {i : Fin m // i ≠ j} = m-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  calc
    _ ≤ ((univ.filter (fun J => response x j J ∈ Z)).card:ℝ) /
        Fintype.card (UpperPairs (Fin m) → K) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
    _ = _ := by simpa [Z, hc] using h


/-- Singular forms in the independent upper-entry model. -/
def singular (K : Type*) [Field K] [Fintype K] (m : ℕ) : Finset (UpperPairs (Fin m) → K) := by
  classical
  exact univ.filter fun J => LinearMap.ker (matrix J).toBilin' ≠ ⊥

/-- A finite upper bound on the probability of singularity. Counting all
radical vectors, including zero, gives `(p+1)/p²`, sufficient for a
positive-probability intersection with the two rare exceptional events. -/
theorem singular_fraction [Fintype K] [DecidableEq K] {m : ℕ} (hm : 0 < m)
    (heven : Even m) (h2 : (2:K) ≠ 0) :
    ((singular K m).card : ℝ) / Fintype.card (UpperPairs (Fin m) → K) ≤
      (Fintype.card K+1 : ℝ) / (Fintype.card K : ℝ)^2 := by
  classical
  let Form := UpperPairs (Fin m) → K
  let Word := Fin m → K
  let C : ℝ := Fintype.card Form
  let P : ℝ := Fintype.card K
  let R (J : Form) := LinearMap.ker (matrix J).toBilin'
  let rad (J : Form) : Finset Word := univ.filter (fun x => x ∈ R J)
  let hits (x : Word) : Finset Form := univ.filter (fun J => x ∈ R J)
  have hC : 0 < C := by dsimp [C]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have exchange : (∑ J : Form, ((rad J).card : ℝ)/C) = ∑ x : Word, ((hits x).card : ℝ)/C := by
    rw [← sum_div, ← sum_div]
    congr 1
    simp only [rad, hits, Finset.natCast_card_filter]
    exact Finset.sum_comm
  have point (x : Word) : ((hits x).card : ℝ)/C ≤ 1/P^(m-1) + (if x=0 then 1 else 0) := by
    by_cases hz : x=0
    · subst x
      simp [hits, C, hC.ne', hP.le]
    · rw [if_neg hz,add_zero]
      exact fixed_vector_probability x hz
  have hupper : (∑ J : Form, ((rad J).card : ℝ)/C) ≤ P+1 := by
    rw [exchange]
    apply (sum_le_sum (fun x _ => point x)).trans
    have hpPow : P^m = P^(m-1) * P := by
      rw [← pow_succ]
      congr 1
      omega
    have hwcard : (Fintype.card Word : ℝ) = P^m := by simp [Word, P]
    have one : (∑ x : Word, if x=0 then (1:ℝ) else 0) = 1 := by
      change (∑ x : Fin m → K, if x=0 then (1:ℝ) else 0) = 1
      simp
    rw [sum_add_distrib,one,sum_const,card_univ,nsmul_eq_mul,hwcard,hpPow]
    field_simp
    exact le_rfl
  have hlow (J : Form) : (if J ∈ singular K m then P^2 else 0) ≤ ((rad J).card:ℝ) := by
    split_ifs with hJ
    · have hR : R J ≠ ⊥ := (mem_filter.mp hJ).2
      have hd := even_nullity (matrix_isAlt J h2) h2 (by simpa [Word] using heven :
        Even (Module.finrank K (Fin m → K)))
      have hrpos : Module.finrank K (R J) ≠ 0 := fun he => hR (Submodule.finrank_eq_zero.mp he)
      have hdim : 2 ≤ Module.finrank K (R J) := by
        change Even (Module.finrank K (R J)) at hd
        obtain ⟨t,ht⟩ := hd
        omega
      have hcard : (rad J).card = Fintype.card (R J) := by
        rw [Fintype.card_of_subtype (rad J)]
        simp [rad]
      rw [hcard, Module.card_eq_pow_finrank (K:=K)]
      dsimp [P]
      exact_mod_cast Nat.pow_le_pow_right (Fintype.card_pos : 0<Fintype.card K) hdim
    · positivity
  have hlo : ((singular K m).card:ℝ) * P^2 / C ≤ P+1 := by
    apply le_trans _ hupper
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hC.le
    calc
      _ = ∑ J : Form, (if J ∈ singular K m then P^2 else 0) := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ _ := sum_le_sum (fun J _ => hlow J)
  change ((singular K m).card : ℝ)/C ≤ (P+1)/P^2
  apply (le_div_iff₀ (pow_pos hP 2)).2
  simpa [div_mul_eq_mul_div] using hlo

end Nonadditivity.ChartCore
