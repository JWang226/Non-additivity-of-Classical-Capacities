import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Change of mask law and evaluation of the mean masked Weyl purity.
All statements are finite sums and apply at any total coordinate count. -/
namespace Nonadditivity.Tilt

open Finset

/-- Finite relative-entropy change of measure (strictly positive laws). -/
theorem changeOfMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    (μ ν F : ι → ℝ) (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hF : ∀ i, 0 < F i) (h1 : ∑ i, μ i = 1) :
    ∑ i, μ i * Real.log (F i) ≤
      (∑ i, μ i * Real.log (μ i / ν i)) + Real.log (∑ i, ν i * F i) := by
  classical
  let Z := ∑ i, ν i * F i
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => mul_pos (hν i) (hF i)) Finset.univ_nonempty
  have each (i : ι) : μ i * Real.log (F i) ≤
      μ i * Real.log (μ i / ν i) + μ i * Real.log Z + (ν i * F i)/Z - μ i := by
    have hp := Real.log_le_sub_one_of_pos
      (div_pos (mul_pos (hν i) (hF i)) (mul_pos (hμ i) hZ))
    rw [Real.log_div (mul_pos (hν i) (hF i)).ne' (mul_pos (hμ i) hZ).ne',
        Real.log_mul (hν i).ne' (hF i).ne', Real.log_mul (hμ i).ne' hZ.ne'] at hp
    have hp' := mul_le_mul_of_nonneg_left hp (hμ i).le
    have cancel : μ i * ((ν i * F i)/(μ i * Z)) = (ν i * F i)/Z := by
      field_simp [(hμ i).ne', hZ.ne']
    simp only [mul_sub, cancel, mul_one] at hp'
    rw [Real.log_div (hμ i).ne' (hν i).ne']
    linarith only [hp']
  have sumle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_div, h1, one_mul] at sumle
  change _ ≤ _ + _ + Z / Z - 1 at sumle
  rw [div_self hZ.ne', add_sub_cancel_right] at sumle
  exact sumle

/-- With independent retention, a fixed Weyl label survives with probability
\(w^{|\mathrm{supp}|}\). The identity itself is a polynomial identity. -/
theorem supportSurvival {m : ℕ} (w : ℝ) (S : Finset (Fin m)) :
    (∑ b : Fin m → Bool, (∏ i, if b i then w else 1-w) *
      (if ∀ j ∈ S, b j = true then (1 : ℝ) else 0)) = w ^ S.card := by
  classical
  let g (i : Fin m) (bit : Bool) : ℝ :=
    (if bit then w else 1-w) * (if i ∈ S then (if bit then 1 else 0) else 1)
  have form (b : Fin m → Bool) :
      (∏ i, g i (b i)) = (∏ i, if b i then w else 1-w) *
        (if ∀ j ∈ S, b j = true then (1 : ℝ) else 0) := by
    unfold g
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ j ∈ S, b j = true
    · rw [if_pos h]
      exact Finset.prod_eq_one (by intro i _; by_cases hi : i ∈ S <;> simp [hi, h])
    · rw [if_neg h]
      push Not at h
      obtain ⟨j, hj, hb⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hb])
  simp_rw [← form]
  rw [← Fintype.prod_sum]
  have row (i : Fin m) : (∑ bit, g i bit) = if i ∈ S then w else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> simp [g, hi]
  simp_rw [row]
  simp

/-- The change from masks to weight moments used in the all-length converse. -/
theorem averagedMaskedScore {m : ℕ} {V : Type*} [Fintype V]
    (w : ℝ) (support : V → Finset (Fin m)) (a : V → ℝ) :
    (∑ b : Fin m → Bool, (∏ i, if b i then w else 1-w) *
      (∑ v, (if ∀ i ∈ support v, b i = true then (1:ℝ) else 0) * a v)) =
    ∑ v, w ^ (support v).card * a v := by
  classical
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, supportSurvival]


/-- The probability of a mask under independent retention. -/
noncomputable def maskMass {m : ℕ} (q : ℝ) (b : Fin m → Bool) : ℝ :=
  ∏ i, if b i then q else 1-q

private theorem mass_pos {m : ℕ} {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (b : Fin m → Bool) : 0 < maskMass q b :=
  Finset.prod_pos (fun i _ => by cases b i <;> simp [hq, sub_pos.mpr hq'])

private theorem mass_sum {m : ℕ} (q : ℝ) : ∑ b : Fin m → Bool, maskMass q b = 1 := by
  simpa [maskMass] using supportSurvival q (∅ : Finset (Fin m))

private theorem mass_at {m : ℕ} (q : ℝ) (i : Fin m) :
    (∑ b : Fin m → Bool, maskMass q b * (if b i then (1:ℝ) else 0)) = q := by
  simpa [maskMass] using supportSurvival q ({i} : Finset (Fin m))

/-- The relative entropy of two product mask laws is the number of sites
times the binary relative entropy. -/
theorem maskRelativeEntropy {m : ℕ} {v w : ℝ} (hv : 0 < v) (hv' : v < 1)
    (hw : 0 < w) (hw' : w < 1) :
    (∑ b : Fin m → Bool, maskMass v b * Real.log (maskMass v b / maskMass w b)) =
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) := by
  let a := Real.log (v/w)
  let c := Real.log ((1-v)/(1-w))
  have split (b : Fin m → Bool) : Real.log (maskMass v b / maskMass w b) =
      ∑ i, ((if b i then (1:ℝ) else 0) * (a-c) + c) := by
    unfold maskMass
    rw [← Finset.prod_div_distrib, Real.log_prod]
    · apply Finset.sum_congr rfl
      intro i _
      cases b i <;> simp [a, c]
    · intro i _
      cases b i <;> simp [hv.ne', hw.ne', (sub_pos.mpr hv').ne', (sub_pos.mpr hw').ne']
  simp_rw [split, Finset.mul_sum]
  rw [Finset.sum_comm]
  have fixed (i : Fin m) :
      (∑ b : Fin m → Bool, maskMass v b * ((if b i then (1:ℝ) else 0) * (a-c) + c)) =
        v * a + (1-v) * c := by
    simp_rw [mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mass_at, mass_sum]
    ring
  simp_rw [fixed]
  simp [a, c, mul_add]

/-- Bounding a radial Weyl moment bounds the mask-averaged entropy deficit.
The caller supplies the pointwise entropy-versus-purity bound. -/
theorem entropyDeficitFromMoment {m : ℕ} {V : Type*} [Fintype V]
    (support : V → Finset (Fin m)) (a : V → ℝ) (f : (Fin m → Bool) → ℝ)
    {v w R : ℝ} (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hpos : ∀ b : Fin m → Bool, 0 < ∑ x,
      (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x)
    (hdef : ∀ b : Fin m → Bool, f b ≤ Real.log (∑ x,
      (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x))
    (hmoment : (∑ x, w ^ (support x).card * a x) ≤ Real.exp R) :
    (∑ b : Fin m → Bool, maskMass v b * f b) ≤
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + R := by
  let F (b : Fin m → Bool) := ∑ x, (if ∀ i ∈ support x, b i = true then (1:ℝ) else 0) * a x
  have bound := changeOfMeasure (maskMass v) (maskMass w) F (mass_pos hv hv')
    (mass_pos hw hw') hpos (mass_sum v)
  rw [maskRelativeEntropy hv hv' hw hw'] at bound
  have heq : (∑ b : Fin m → Bool, maskMass w b * F b) = ∑ x, w ^ (support x).card * a x :=
    averagedMaskedScore w support a
  have hZ : 0 < ∑ b : Fin m → Bool, maskMass w b * F b :=
    Finset.sum_pos (fun b _ => mul_pos (mass_pos hw hw' b) (hpos b)) Finset.univ_nonempty
  have hlog := Real.log_le_log hZ (heq.le.trans hmoment)
  rw [Real.log_exp] at hlog
  exact (Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    mul_le_mul_of_nonneg_left (hdef b) (mass_pos hv hv' b).le)).trans
    (bound.trans (add_le_add_right hlog _))

end Nonadditivity.Tilt
