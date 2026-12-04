import CapacityGap.SMFiniteTiltLocal

/-! Passing from the original-mask slope and collision bounds to the finite
rejection estimate for the single-coordinate test on its normalized law. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open SMFiniteBin Entropy Affinity SMBinWidth PhysicalSprinkling MaskDerivative Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- The omitted-site law turns the relative entropy in bits into the derivative
of the normalized mask deficit of the same physical input. -/
theorem omitted_slope (P : System p m d) (ρ : DensityMatrix d) (hm : 0 < m)
    {l : ℝ} (hl : l < 1) :
    let a := fun j : (Fin m → Bool) × Fin m => state P ρ (Function.update j.1 j.2 true)
    let b := fun j : (Fin m → Bool) × Fin m => state P ρ j.1
    let h := fun v => mean (deficit P ρ) v / ((m:ℝ)*Real.log 2)
    (∑ j, omittedWeight l j*(relativeEntropy (a j) (b j)/Real.log 2)) = deriv h l := by
  intro a b h
  have mpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have wpos := sub_pos.mpr hl
  have logpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have tangent : deriv h l = deriv (mean (deficit P ρ)) l / ((m:ℝ)*Real.log 2) :=
    (((mean_hasDerivAt (deficit P ρ) l).differentiableAt.hasDerivAt).div_const _).deriv
  let d' (T : Fin m → Bool) (i : Fin m) := deficit P ρ (Function.update T i true)-deficit P ρ T
  have derive := eligible_slope (deficit P ρ) l
  have terms (T : Fin m → Bool) (i : Fin m) :
      omittedWeight l (T,i)*(relativeEntropy (a (T,i)) (b (T,i))/Real.log 2) =
      (Tilt.maskMass l T*(if T i then 0 else d' T i))/((m:ℝ)*(1-l)*Real.log 2) := by
    cases hb : T i
    · simp only [omittedWeight, hb, Bool.false_eq_true, if_false, a, b,
        eligible_identity P ρ T i hb, d']
      field_simp [mpos.ne', wpos.ne', logpos.ne']
    · simp [omittedWeight, hb]
  rw [Fintype.sum_prod_type]
  simp_rw [terms]
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  change mean (fun T => ∑ i, if T i then 0 else d' T i) l / _ = _
  rw [derive,tangent]
  field_simp [mpos.ne', wpos.ne', logpos.ne']

/-- Replacing the sum over sites with any enumeration of the complement
recovers the normalized Bernoulli law used in the finite tilt inequality. -/
theorem omitted_average {m : ℕ} (l : ℝ) (r : (Fin m → Bool) → ℕ)
    (e : ∀ T, Fin (r T) ≃ {i : Fin m // i ∉ Collision.trueSites T})
    (f : ((Fin m → Bool) × Fin m) → ℝ) :
    (∑ j, omittedWeight l j * f j) =
      ((∑ T, Tilt.maskMass l T * ∑ j, f (T, ((e T) j).val))/(m:ℝ))/(1-l) := by
  classical
  have each (T : Fin m → Bool) (i : Fin m) : omittedWeight l (T,i)*f (T,i) =
      Tilt.maskMass l T * (if i ∈ Collision.trueSites T then 0 else f (T,i)) / ((m:ℝ)*(1-l)) := by
    cases h : T i <;> simp [omittedWeight,Collision.trueSites,h,div_mul_eq_mul_div]
  have count (T : Fin m → Bool) : (∑ i, if i ∈ Collision.trueSites T then 0 else f (T,i)) =
      ∑ j, f (T,((e T) j).val) := by
    calc
      _ = ∑ i : {i : Fin m // i ∉ Collision.trueSites T}, f (T,i.val) := by
        calc
          _ = ∑ i ∈ univ.filter (fun i => i ∉ Collision.trueSites T), f (T,i) := by
            rw [Finset.sum_filter]; simp only [ite_not]
          _ = _ := Finset.sum_subtype _ (fun _ => by simp) _
      _ = _ := ((e T).sum_comp (fun i => f (T,i.val))).symm
  rw [Fintype.sum_prod_type]
  simp_rw [each]
  simp only [←Finset.sum_div, ←Finset.mul_sum, count, div_div]

end Nonadditivity.SMFiniteTilt
