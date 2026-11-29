import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import CapacityGap.MaskedPurity
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier attenuation for uniform fixed-size lists

The second channel reveals a uniform list at each coordinate. Averaging the
squared Fourier coefficient of that list counts one-point and two-point
inclusions separately. -/

noncomputable section

open scoped BigOperators ComplexConjugate Matrix
open Finset

namespace Nonadditivity.ListMoment

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem expand_square (H : Finset A) (f : A → ℂ) :
    (Complex.normSq (∑ x ∈ H, f x) : ℂ) =
      ∑ x, ∑ y, if {x,y} ⊆ H then f x * conj (f y) else 0 := by
  classical
  have hsum : ∑ x ∈ H, f x = ∑ x, if x ∈ H then f x else 0 := by simp
  rw [← Complex.mul_conj, hsum]
  rw [map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, apply_ite conj, map_zero]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [Finset.insert_subset_iff, hx, hy]

private theorem raw_sum {h : ℕ} (hh : 2 ≤ h) (f : A → ℂ)
    (hf : ∀ x, Complex.normSq (f x) = 1) (hzero : ∑ x, f x = 0) :
    (∑ H ∈ (Finset.univ : Finset A).powersetCard h, Complex.normSq (∑ x ∈ H, f x)) =
    (Fintype.card A : ℝ) * (((Fintype.card A - 1).choose (h-1) : ℕ) -
      ((Fintype.card A - 2).choose (h-2) : ℝ)) := by
  classical
  let L := (Finset.univ : Finset A).powersetCard h
  let D : ℂ := (Fintype.card A - 1).choose (h - 1)
  let O : ℂ := (Fintype.card A - 2).choose (h - 2)
  have count (x y : A) :
      (∑ H ∈ L, if {x,y} ⊆ H then f x * conj (f y) else 0) =
        (if x = y then D else O) * (f x * conj (f y)) := by
    have hpair : ({x,y} : Finset A).card ≤ h :=
      le_trans (Finset.card_le_two) hh
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) hpair]
    by_cases he : x = y
    · subst y
      simp [D]
    · simp [he, D, O]
  have term (x y : A) : (if x = y then D else O) * (f x * conj (f y)) =
      (if y = x then D - O else 0) + O * (f x * conj (f y)) := by
    by_cases he : x = y
    · subst y
      simp [Complex.mul_conj, hf]
    · simp [he, Ne.symm he]
  apply Complex.ofReal_injective
  push_cast
  change (∑ H ∈ L, (Complex.normSq (∑ x ∈ H, f x) : ℂ)) =
    (Fintype.card A : ℂ) * (D - O)
  simp_rw [expand_square]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := L), count, term, Finset.sum_add_distrib]
  simp [← Finset.mul_sum, ← map_sum, hzero, mul_sub]

/-- Uniform-list mean attenuation for any nonzero frequency of the standard
additive character. The formula includes singleton and full-alphabet lists. -/
theorem subset_fourier_attenuation {p h : ℕ} [NeZero p] (hp : 1 < p)
    (hh : 0 < h) (hhp : h ≤ p) (a : ZMod p) (ha : a ≠ 0) :
    (∑ H ∈ (Finset.univ : Finset (ZMod p)).powersetCard h,
        Complex.normSq ((∑ y ∈ H, ZMod.stdAddChar (a*y)) / (h : ℂ))) /
        (p.choose h : ℝ) = ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ)-1)) := by
  classical
  let f := fun y : ZMod p => ZMod.stdAddChar (a*y)
  have hf (x) : Complex.normSq (f x) = 1 := Circle.normSq_coe _
  have hzero : ∑ x, f x = 0 := by
    simpa only [f, mul_comm a, if_neg ha, Nat.cast_zero] using
      AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p)
  have hP : (p : ℝ) ≠ 0 := by positivity
  have hH : (h : ℝ) ≠ 0 := by positivity
  have hP' : (p : ℝ) - 1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hC : (p.choose h : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hhp).ne'
  change (∑ H ∈ (Finset.univ : Finset (ZMod p)).powersetCard h,
    Complex.normSq ((∑ y ∈ H, f y) / (h : ℂ))) / (p.choose h : ℝ) = _
  simp only [Complex.normSq_div, Complex.normSq_natCast, ← Finset.sum_div]
  by_cases h1 : h = 1
  · subst h
    simp [Finset.powersetCard_one, hf, ZMod.card, hP, hP']
  have h2 : 2 ≤ h := by omega
  rw [raw_sum h2 f hf hzero, ZMod.card]
  have ratio {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
      (((n-1).choose (k-1) : ℕ) : ℝ) = (n.choose k : ℝ) * k / n := by
    apply (eq_div_iff (by positivity)).2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [Nat.add_one_sub_one, ← Nat.cast_mul]
    exact_mod_cast (Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq n k)
  have hD := ratio (n := p) (k := h) (by omega) hh
  have hO := ratio (n := p-1) (k := h-1) (by omega) (by omega)
  rw [show p-2 = (p-1)-1 by omega, show h-2 = (h-1)-1 by omega, hO, hD]
  push_cast [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_sub (by omega : 1 ≤ p)]
  field_simp
  ring

/-- Conditional normalized Fourier amplitude of the list at one site. -/
def coefficient {p : ℕ} [NeZero p] (h : ℕ) (H : Finset (ZMod p)) (a : ZMod p) : ℂ :=
  (∑ y ∈ H, ZMod.stdAddChar (a*y)) / (h : ℂ)

/-- The average over one list from each independent block coordinate is exactly
u raised to the number of nonzero coordinates of the frequency word. -/
theorem independent_lists {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p h : ℕ} [NeZero p] (hp : 1 < p) (hh : 0 < h) (hhp : h ≤ p)
    (a : ι → ZMod p) :
    (∑ L : ι → ↥((Finset.univ : Finset (ZMod p)).powersetCard h),
      ∏ i, Complex.normSq (coefficient h (L i) (a i)) / (p.choose h : ℝ)) =
    (((p : ℝ)-h) / ((h : ℝ)*((p : ℝ)-1))) ^ (Finset.univ.filter (fun i => a i ≠ 0)).card := by
  classical
  let lists := (Finset.univ : Finset (ZMod p)).powersetCard h
  let u := ((p : ℝ)-h) / ((h : ℝ)*((p : ℝ)-1))
  have hc : (p.choose h : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hhp).ne'
  have site (v : ZMod p) :
      (∑ L : ↥lists, Complex.normSq (coefficient h L v) / (p.choose h : ℝ)) =
      if v ≠ 0 then u else 1 := by
    rw [← Finset.sum_div, Finset.sum_coe_sort lists (fun L => Complex.normSq (coefficient h L v))]
    by_cases hv : v = 0
    · subst v
      have he (H : Finset (ZMod p)) (hH : H ∈ lists) : coefficient h H 0 = 1 := by
        have hsize := (Finset.mem_powersetCard.mp hH).2
        simp [coefficient, hsize, Nat.ne_of_gt hh]
      rw [Finset.sum_congr rfl (fun H hH => congrArg Complex.normSq (he H hH))]
      simp [lists, ZMod.card, hc]
    · simpa [hv, lists, u, coefficient] using subset_fourier_attenuation hp hh hhp v hv
  rw [← Fintype.prod_sum (fun i (L : ↥lists) => Complex.normSq (coefficient h L (a i)) / (p.choose h : ℝ))]
  simp_rw [site]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]


/-- For the second channel's conditional states, Parseval and the product
Fourier action identify the actual mean normalized purity with the radial
moment of the input. The input may be entangled across all coordinates. -/
theorem expected_normalized_purity {ι d : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [DecidableEq d] [Nonempty d] {p h : ℕ} [NeZero p]
    (hp : 1 < p) (hh : 0 < h) (hhp : h ≤ p)
    (W : (ι → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (ι → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v z, ((W v)ᴴ * W z).trace = if v = z then (Fintype.card d : ℂ) else 0)
    (ρ : Entropy.DensityMatrix d)
    (σ : (ι → ↥((Finset.univ : Finset (ZMod p)).powersetCard h)) → Entropy.DensityMatrix d)
    (hfourier : ∀ L v, ((σ L).matrix * W v).trace =
      (∏ i, coefficient h (L i) (v i)) * (ρ.matrix * W v).trace) :
    (∑ L, ((Fintype.card d : ℝ) * (σ L).purity) / (p.choose h : ℝ) ^ Fintype.card ι) =
    ∑ v : ι → ZMod p, (((p : ℝ)-h) / ((h : ℝ)*((p : ℝ)-1))) ^
      (Finset.univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix * W v).trace := by
  classical
  let C : ℝ := p.choose h
  let num := fun v : ι → ZMod p => Complex.normSq (ρ.matrix * W v).trace
  have pvl (L) := MaskedPurity.parseval W hcard horth (σ L)
  simp_rw [pvl, Finset.sum_div, hfourier, Complex.normSq_mul, map_prod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have step (L : ι → ↥((Finset.univ : Finset (ZMod p)).powersetCard h)) :
      ((∏ i, Complex.normSq (coefficient h (L i) (v i))) * num v) / C ^ Fintype.card ι =
      (∏ i, Complex.normSq (coefficient h (L i) (v i)) / C) * num v := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    ring
  change (∑ L : ι → ↥((Finset.univ : Finset (ZMod p)).powersetCard h),
    ((∏ i, Complex.normSq (coefficient h (L i) (v i))) * num v) / C ^ Fintype.card ι) = _
  simp_rw [step]
  rw [← Finset.sum_mul]
  rw [independent_lists hp hh hhp v]


end Nonadditivity.ListMoment
