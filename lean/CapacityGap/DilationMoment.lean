import CapacityGap.Dilation

/-! Fourier attenuation for a uniformly dilated interval. -/

noncomputable section
namespace Nonadditivity.Dilation

open Finset
open scoped ComplexConjugate Matrix

variable {p h : ℕ} [Fact p.Prime]

@[simp] theorem coefficient_zero (hh : 0 < h) (a : (ZMod p)ˣ) :
    coefficient h a 0 = 1 := by
  simp [coefficient, hh.ne']

private theorem conjugate_character (x : ZMod p) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem character_orthogonality (hhp : h ≤ p) (v : ZMod p) (hv : v ≠ 0)
    (i j : Fin h) :
    (∑ a : ZMod p, ZMod.stdAddChar (v * (a * (i.val : ZMod p))) *
      conj (ZMod.stdAddChar (v * (a * (j.val : ZMod p))))) =
      if j = i then (p : ℂ) else 0 := by
  have diff (a : ZMod p) :
      v * (a * (i.val : ZMod p)) + -(v * (a * (j.val : ZMod p))) =
        a * (v * ((i.val : ZMod p) - (j.val : ZMod p))) := by ring
  simp_rw [conjugate_character, ← AddChar.map_add_eq_mul, diff]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  have casts : (i.val : ZMod p) = (j.val : ZMod p) ↔ i = j := by
    refine ⟨fun eq => Fin.ext ?_, fun eq => congrArg (fun k : Fin h => (k.val : ZMod p)) eq⟩
    simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hhp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hhp)] using congrArg ZMod.val eq
  simp [hv, sub_eq_zero, casts, eq_comm]

/-- Averaging the conditional squared Fourier coefficient over the actual
public multipliers gives the same attenuation at every nonzero frequency. -/
theorem fourier_attenuation (hh : 0 < h) (hhp : h ≤ p) (v : ZMod p) (hv : v ≠ 0) :
    (∑ a : (ZMod p)ˣ, Complex.normSq (coefficient h a v)) /
        (Fintype.card (ZMod p)ˣ : ℝ) = ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1)) := by
  classical
  let f (a : ZMod p) := ∑ i : Fin h, ZMod.stdAddChar (v * (a * (i.val : ZMod p)))
  have complete : (∑ a : ZMod p, Complex.normSq (f a)) = (h : ℝ) * p := by
    apply Complex.ofReal_injective
    push_cast
    simp only [f, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p))),
      character_orthogonality hhp v hv]
    simp
  have units_sum : (∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) =
      ∑ a : {a : ZMod p // a ≠ 0}, Complex.normSq (f a.val) :=
    unitsEquivNeZero.sum_comp (fun a : {a : ZMod p // a ≠ 0} => Complex.normSq (f a.val))
  have remove_zero := Fintype.sum_eq_add_sum_subtype_ne (fun a => Complex.normSq (f a)) 0
  have at_zero : f 0 = (h : ℂ) := by simp [f]
  rw [complete, at_zero, Complex.normSq_natCast, ← units_sum] at remove_zero
  have unit_value : (∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) =
      (h : ℝ) * p - h^2 := by linarith only [remove_zero]
  simp only [coefficient, Complex.normSq_div, Complex.normSq_natCast, ← Finset.sum_div]
  change ((∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) / _) / _ = _
  rw [unit_value, Fintype.card_units, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  have nh : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have np : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  push_cast
  field_simp

/-- Independent public multipliers attenuate a word by one factor for each
nonzero frequency coordinate. -/
theorem independent_multipliers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hh : 0 < h) (hhp : h ≤ p) (v : ι → ZMod p) :
    (∑ A : ι → (ZMod p)ˣ, ∏ i,
      Complex.normSq (coefficient h (A i) (v i)) / (Fintype.card (ZMod p)ˣ : ℝ)) =
    (((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))) ^
      (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  classical
  let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
  have site (k : ZMod p) :
      (∑ a : (ZMod p)ˣ, Complex.normSq (coefficient h a k) /
        (Fintype.card (ZMod p)ˣ : ℝ)) = if k ≠ 0 then u else 1 := by
    rw [← Finset.sum_div]
    by_cases hk : k = 0
    · simp [hk, coefficient_zero hh]
    · simpa only [if_pos hk, u] using fourier_attenuation hh hhp k hk
  rw [← Fintype.prod_sum (fun i (a : (ZMod p)ˣ) =>
    Complex.normSq (coefficient h a (v i)) / (Fintype.card (ZMod p)ˣ : ℝ))]
  simp_rw [site]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- The multipliers in the receiver's record give the stated mean normalized
purity for any input state, including states entangled across coordinates. -/
theorem expected_normalized_purity {ι d : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [DecidableEq d] [Nonempty d] (hh : 0 < h) (hhp : h ≤ p)
    (W : (ι → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (ι → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v z, ((W v)ᴴ * W z).trace = if v = z then (Fintype.card d : ℂ) else 0)
    (ρ : Entropy.DensityMatrix d) (σ : (ι → (ZMod p)ˣ) → Entropy.DensityMatrix d)
    (hfourier : ∀ A v, ((σ A).matrix * W v).trace =
      (∏ i, coefficient h (A i) (v i)) * (ρ.matrix * W v).trace) :
    (∑ A, ((Fintype.card d : ℝ) * (σ A).purity) / (Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card ι) =
    ∑ v : ι → ZMod p, (((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))) ^
      (Finset.univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix * W v).trace := by
  classical
  let C : ℝ := Fintype.card (ZMod p)ˣ
  let num := fun v : ι → ZMod p => Complex.normSq (ρ.matrix * W v).trace
  have parseval (A) := MaskedPurity.parseval W hcard horth (σ A)
  simp_rw [parseval, Finset.sum_div, hfourier, Complex.normSq_mul, map_prod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have distribute (A : ι → (ZMod p)ˣ) :
      ((∏ i, Complex.normSq (coefficient h (A i) (v i))) * num v) / C ^ Fintype.card ι =
      (∏ i, Complex.normSq (coefficient h (A i) (v i)) / C) * num v := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    ring
  change (∑ A : ι → (ZMod p)ˣ,
    ((∏ i, Complex.normSq (coefficient h (A i) (v i))) * num v) / C ^ Fintype.card ι) = _
  simp_rw [distribute]
  rw [← Finset.sum_mul, independent_multipliers hh hhp v]

end Nonadditivity.Dilation
