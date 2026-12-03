import CapacityGap.NonadditiveFormRestriction

/-! Nonsingular extensions of a fixed nonsingular principal subform. -/

noncomputable section
namespace Nonadditivity.NonadditiveForm

open Finset RandomForm
open scoped Classical

variable {p m M : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "Form" n => UpperPairs (Fin n) → K

def restrictHom (e : Fin m ↪o Fin M) : (Form M) →+ (Form m) where
  toFun := restrict e
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem restrictHom_apply (e : Fin m ↪o Fin M) (J : Form M) :
    restrictHom e J = restrict e J := rfl

theorem restrict_surjective (e : Fin m ↪o Fin M) :
    Function.Surjective (restrictHom (p:=p) e) := by
  intro A
  let f := Function.extend (edges e) A (fun _ => 0)
  refine ⟨f, funext fun i => ?_⟩
  change Function.extend (edges e) A (fun _ => (0 : K)) ((edges e) i) = A i
  exact (edges e).injective.extend_apply A _ i

/-- The observed radical equations away from a pivot use independent edges
even after all the entries of a disjoint principal block have been fixed. -/
private def response (x : Fin M → K) (j : Fin M) :
    (Form M) →+ ({i : Fin M // i ≠ j} → K) where
  toFun J i := ∑ t, x t * ChartCore.matrix J t i.val
  map_zero' := by ext i; simp [ChartCore.matrix]
  map_add' J H := by
    ext i
    change (∑ t, x t * ChartCore.matrix (J+H) t i.val) = _ + _
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rcases lt_trichotomy t i.val with h|h|h
    · simp [ChartCore.matrix, h, mul_add]
    · simp [ChartCore.matrix, h]
    · simp [ChartCore.matrix, h, h.not_gt, mul_add, neg_add_rev, mul_neg]
      ring

private theorem correction (e : Fin m ↪o Fin M) (x : Fin M → K)
    {j : Fin M} (outside : j ∉ Set.range e) (hj : x j ≠ 0)
    (y : {i : Fin M // i ≠ j} → K) :
    ∃ C : Form M, restrict e C = 0 ∧ response x j C = y := by
  let C (a : UpperPairs (Fin M)) : K :=
    if ha : a.val.1 = j then y ⟨a.val.2, fun hz => (ne_of_lt a.property) (ha.trans hz.symm)⟩ / x j
    else if a.val.2 = j then -(y ⟨a.val.1,ha⟩ / x j) else 0
  have different (i : Fin m) : e i ≠ j := fun eq => outside ⟨i,eq⟩
  refine ⟨C, funext (fun a => ?_), funext (fun i => ?_)⟩
  · simp [restrict, edges, C, different]
  · change ∑ t, x t * ChartCore.matrix C t i.val = y i
    rw [sum_eq_single j]
    · have he : ChartCore.matrix C j i.val = y i / x j := by
        rcases lt_or_gt_of_ne i.property with h|h <;>
          simp [ChartCore.matrix, C, h, h.not_gt, i.property]
      rw [he]
      field_simp
    · intro t _ ht
      have he : ChartCore.matrix C t i.val = 0 := by
        rcases lt_trichotomy t i.val with h|h|h <;> simp_all [ChartCore.matrix,C,i.property]
      rw [he, mul_zero]
    · simp

private theorem column_eq {J : Form M} {x : Fin M → K}
    (hx : x ∈ LinearMap.ker (ChartCore.matrix J).toBilin') (j : Fin M) :
    (∑ t, x t * ChartCore.matrix J t j) = 0 := by
  have hh := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Pi.single j 1)
  simpa [Matrix.toBilin'_apply, Pi.single_apply, mul_ite] using hh

private theorem supported_radical (e : Fin m ↪o Fin M) (x : Fin M → K)
    (support : ∀ j, j ∉ Set.range e → x j = 0) (J : Form M)
    (nondegenerate : LinearMap.ker (ChartCore.matrix (restrict e J)).toBilin' = ⊥)
    (hx : x ∈ LinearMap.ker (ChartCore.matrix J).toBilin') : x = 0 := by
  classical
  have small : (x ∘ e) ∈ LinearMap.ker (ChartCore.matrix (restrict e J)).toBilin' := by
    apply LinearMap.mem_ker.mpr
    apply (Pi.basisFun K (Fin m)).ext
    intro j
    have eq : (∑ i, x (e i) * ChartCore.matrix J (e i) (e j)) =
        ∑ t : Fin M, x t * ChartCore.matrix J t (e j) := by
      let f (t : Fin M) := x t * ChartCore.matrix J t (e j)
      change (∑ i, f (e.toEmbedding i)) = ∑ t, f t
      rw [← Finset.sum_map (Finset.univ : Finset (Fin m)) e.toEmbedding f]
      apply Finset.sum_subset (subset_univ _)
      intro t _ ht
      have off : t ∉ Set.range e := by
        rintro ⟨i,rfl⟩
        exact ht (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      simp [f, support t off]
    simpa [Matrix.toBilin'_apply, Pi.basisFun_apply, Pi.single_apply, mul_ite,
      matrix_restrict, Function.comp_def] using eq.trans (column_eq hx (e j))
  rw [nondegenerate, Submodule.mem_bot] at small
  funext j
  by_cases inside : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := inside
    exact congrFun small i
  · exact support j inside

private theorem outside_hits (e : Fin m ↪o Fin M) (B : Finset (Form m))
    (x : Fin M → K) {j : Fin M} (outside : j ∉ Set.range e) (hj : x j ≠ 0) :
    ((univ.filter (fun J : Form M => restrict e J ∈ B ∧
      x ∈ LinearMap.ker (ChartCore.matrix J).toBilin')).card : ℝ) / Fintype.card (Form M) ≤
      (B.card : ℝ) / Fintype.card (Form m) / (p : ℝ)^(M-1) := by
  let H := (restrictHom e).prod (response x j)
  have onto : Function.Surjective H := by
    rintro ⟨A,y⟩
    obtain ⟨J, eq⟩ := restrict_surjective e A
    obtain ⟨C, cr, cy⟩ := correction e x outside hj (y-response x j J)
    refine ⟨J+C, Prod.ext ?_ ?_⟩
    · change restrictHom e (J+C)=A
      rw [map_add, eq, show restrictHom e C = 0 from cr, add_zero]
    · change response x j (J+C)=y
      rw [map_add, cy, add_sub_cancel]
  let E := B.product ({0} : Finset ({i : Fin M // i ≠ j} → K))
  have sub : univ.filter (fun J : Form M => restrict e J ∈ B ∧
      x ∈ LinearMap.ker (ChartCore.matrix J).toBilin') ⊆ univ.filter (fun J => H J ∈ E) := by
    intro J h
    obtain ⟨proj, rad⟩ := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (restrict e J, response x j J) ∈ B.product {0}
    refine mem_product.mpr ⟨proj, ?_⟩
    apply mem_singleton.mpr
    exact funext (fun i => column_eq rad i.val)
  have count := ListRecovery.fraction_preimage H onto E
  have size : Fintype.card {i : Fin M // i ≠ j} = M-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub) : (_:ℝ) ≤ _) (by positivity)).trans
  rw [count]
  simp [E, size, div_div]

/-- Conditioning the smaller coordinate block to belong to any set of
nonsingular forms leaves a fixed positive probability of a nonsingular
extension, independently of both dimensions. -/
theorem nonsingular_extensions (e : Fin m ↪o Fin M) (hM : 0 < M) (even : Even M)
    (two : (2 : K) ≠ 0) (B : Finset (Form m))
    (nonsingular : ∀ A ∈ B, A ∉ ChartCore.singular K m) :
    (1 - (p : ℝ) / ((p : ℝ)^2 - 1)) * ((B.card : ℝ) / Fintype.card (Form m)) ≤
      ((univ.filter (fun J : Form M => restrict e J ∈ B ∧ J ∉ ChartCore.singular K M)).card : ℝ)
        / Fintype.card (Form M) := by
  classical
  let big := ChartCore.singular K M
  let pre := univ.filter (fun J : Form M => restrict e J ∈ B)
  let singular := pre.filter (fun J => J ∈ big)
  let regular := pre.filter (fun J => J ∉ big)
  let C : ℝ := Fintype.card (Form M)
  let b := (B.card : ℝ)/Fintype.card (Form m)
  let R (J : Form M) := LinearMap.ker (ChartCore.matrix J).toBilin'
  let rad (J : Form M) := univ.filter (fun x : Fin M → K => restrict e J ∈ B ∧ x ≠ 0 ∧ x ∈ R J)
  let hits (x : Fin M → K) := univ.filter (fun J : Form M => restrict e J ∈ B ∧ x ≠ 0 ∧ x ∈ R J)
  have hC : 0 < C := by dsimp [C]; positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have projected : (pre.card : ℝ)/C = b := by
    simpa only [pre, C, b, restrictHom_apply] using ListRecovery.fraction_preimage
      (restrictHom (p:=p) e) (restrict_surjective (p:=p) e) B
  have at_x (x : Fin M → K) : ((hits x).card : ℝ)/C ≤ b / (p:ℝ)^(M-1) := by
    by_cases zero : x=0
    · simp [hits, zero]
      positivity
    by_cases pivot : ∃ j, j ∉ Set.range e ∧ x j ≠ 0
    · obtain ⟨j, outside, hj⟩ := pivot
      simpa only [hits, ne_eq, zero, not_false_eq_true, true_and, b, C, R] using
        outside_hits e B x outside hj
    · have support : ∀ j, j ∉ Set.range e → x j = 0 := by simpa using pivot
      have empty : hits x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro J mem
        obtain ⟨good, nz, hx⟩ := (mem_filter.mp mem).2
        have reg : LinearMap.ker (ChartCore.matrix (restrict e J)).toBilin' = ⊥ := by
          simpa [ChartCore.singular] using nonsingular _ good
        exact nz (supported_radical e x support J reg hx)
      rw [empty, card_empty, Nat.cast_zero, zero_div]
      positivity
  have upper : (∑ J : Form M, ((rad J).card : ℝ)/C) ≤ b*p := by
    have swap : (∑ J : Form M, ((rad J).card : ℝ)/C) = ∑ x : Fin M → K, ((hits x).card : ℝ)/C := by
      rw [← sum_div, ← sum_div]
      congr 1
      simp only [rad, hits, natCast_card_filter]
      exact sum_comm
    rw [swap]
    apply (sum_le_sum (fun x _ => at_x x)).trans_eq
    have size : (p : ℝ)^M = (p : ℝ)^(M-1)*p := by rw [← pow_succ]; congr 1; omega
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, Nat.cast_pow, size]
    field_simp
  have lower (J : Form M) :
      (if J ∈ singular then (p : ℝ)^2 - 1 else 0) ≤ ((rad J).card : ℝ) := by
    split_ifs with hJ
    · obtain ⟨preJ, singJ⟩ := mem_filter.mp hJ
      have proj := (mem_filter.mp preJ).2
      have nontriv : R J ≠ ⊥ := (mem_filter.mp singJ).2
      have pos : Module.finrank K (R J) ≠ 0 :=
        fun eq => nontriv (Submodule.finrank_eq_zero.mp eq)
      have ev := ChartCore.even_nullity (ChartCore.matrix_isAlt J two) two
        (by simpa using even : Even (Module.finrank K (Fin M → K)))
      change Even (Module.finrank K (R J)) at ev
      obtain ⟨k,eq⟩ := ev
      have rank : 2 ≤ Module.finrank K (R J) := by omega
      let all := univ.filter fun x : Fin M → K => x ∈ R J
      have card_all : all.card = Fintype.card (R J) := by
        rw [Fintype.card_of_subtype all]
        simp [all]
      have erase : rad J = all.erase 0 := by
        ext x
        simp [rad, all, proj]
      have zero : (0 : Fin M → K) ∈ all := by simp [all]
      rw [erase, card_erase_of_mem zero, card_all, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
        Module.card_eq_pow_finrank («K» := K), ZMod.card, Nat.cast_pow]
      exact sub_le_sub_right (by exact_mod_cast Nat.pow_le_pow_right (Fact.out : p.Prime).pos rank) _
    · positivity
  have low := (sum_le_sum (s:=univ) (fun J _ => div_le_div_of_nonneg_right (lower J) hC.le)).trans upper
  rw [← sum_div, ← sum_filter] at low
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at low
  have sprob : (singular.card : ℝ)/C ≤ b * ((p:ℝ)/((p:ℝ)^2-1)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by nlinarith : (0 : ℝ) < (p:ℝ)^2 - 1)).2
    rwa [div_mul_eq_mul_div]
  have partition := card_filter_add_card_filter_not (s:=pre) (p:=fun J => J ∈ big)
  have partition_real : (singular.card : ℝ)/C + (regular.card : ℝ)/C = b := by
    rw [← add_div, ← Nat.cast_add, partition, projected]
  change (1 - (p:ℝ)/((p:ℝ)^2-1)) * b ≤ _
  have find : regular = univ.filter (fun J : Form M => restrict e J ∈ B ∧ J ∉ big) := by
    ext J; simp [regular, pre]
  change _ ≤ ((univ.filter (fun J : Form M => restrict e J ∈ B ∧ J ∉ big)).card : ℝ)/C
  rw [← find]
  linarith only [sprob, partition_real]

end Nonadditivity.NonadditiveForm
