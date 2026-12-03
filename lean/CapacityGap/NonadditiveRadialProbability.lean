import CapacityGap.NonadditiveFixedForm
import CapacityGap.NonadditivePadding
import CapacityGap.NonadditiveRestrictionRates

/-! The good event for a random alternating form implies the manuscript's
physical moment at its specified weight at every blocklength. -/
noncomputable section
namespace Nonadditivity.NonadditiveForm
open CoreTensor Dilation Filter QualitativeParameters
open scoped Matrix

/-- At each sufficiently large even size, every member of the good event is
nonsingular and obeys the single-weight estimate for every Weyl representation
of the physical dimension. The representation is fixed before taking powers. -/
theorem good_single_moment (p : ℕ) [Fact p.Prime] (q : Bounds p) :
    ∀ᶠ k : ℕ in atTop, ∀ J ∈ good p k,
      (ChartCore.matrix J).toBilin'.Nondegenerate ∧
      Nonempty (Representation (ChartCore.matrix J).toBilin' (Fin (p^((2*k)/2)))) ∧
      ∀ X : Representation (ChartCore.matrix J).toBilin' (Fin (p^((2*k)/2))),
        SingleMoment (ChartCore.matrix J).toBilin' X q.u
          (dilationCeiling q + ((2*k : ℕ) : ℝ)^(-(1/8 : ℝ))) := by
  classical
  filter_upwards [NonadditiveRestriction.padding_rates p 0 (dilationCeiling q) 1 zero_lt_one]
    with k hpad
  intro J mem
  obtain ⟨notSingular, A, rfl⟩ := mem_good.mp mem
  let e := inclusion k
  let J := restrict e A.J
  let B := (ChartCore.matrix J).toBilin'
  have regular : LinearMap.ker B = ⊥ := by
    simpa [B, J, e, ChartCore.singular] using notSingular
  have hn : B.Nondegenerate := (ChartCore.matrix_isAlt J A.two_ne_zero).isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun x hx => LinearMap.ker_eq_bot'.mp regular x (LinearMap.ext hx))
  refine ⟨hn, finite_representation J A.two_ne_zero regular, ?_⟩
  intro X n ρ
  apply (NonadditiveRestriction.weighted_moment A e hn X (word_card p (2*k) (even_two_mul k))
    n q.u q.u_pos.le q.u_lt_one.le ρ).trans
  apply Real.exp_le_exp.mpr
  have comparison := mul_le_mul_of_nonneg_left hpad.2.1 (Nat.cast_nonneg (α := ℝ) (n+1))
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, dilationCeiling, q.k_eq, mul_assoc] using comparison

end Nonadditivity.NonadditiveForm
