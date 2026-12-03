import CapacityGap.NonadditiveSingleWeightTests
import CapacityGap.TrialRecovery

/-! Local effects normalized to the exact packing constant of the supplemental
row tests. Normalization preserves the vanishing original-ensemble rejection. -/
noncomputable section
universe u
namespace Nonadditivity.SMPhysicalRows
open LocalTests Finset Filter Topology
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {p : ℕ} [NeZero p]

theorem exact_tests (X : ℕ → Block.{u} p) (K k u l : ℝ) (δ η : ℕ → ℝ)
    (hk : 0 ≤ k) (hu : 0 < u) (hu1 : u < 1) (hK : K = 1+k*u) (hl : l=u*K/(1+k*u^2))
    (hl0 : 0 < l) (hl1 : l < 1) (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hm : Tendsto (fun n => ((X n).m:ℝ)⁻¹) atTop (𝓝 0))
    (hc : Tendsto (fun n => (X n).completionRate l) atTop (𝓝 0))
    (hrad : ∀ n, NonadditiveSingleWeight.radialAt (X n) k u (η n))
    (hsat : ∀ n, (X n).saturated k u l K (δ n)) :
    ∃ P : ∀ n, (X n).Query → (X n).mat,
      (∀ n a, 0 ≤ P n a ∧ P n a ≤ 1 ∧
        ((X n).extendedChannel a).map (P n a) = P n a ∧
        ((X n).channel a.1).map (P n a) ≤ K⁻¹ • (1 : (X n).mat)) ∧
      Tendsto (fun n => (X n).mean l (fun a => 1-(((X n).extra a).matrix*P n a).trace.re))
        atTop (𝓝 0) := by
  obtain ⟨ω,P,_,hw,hpos,he,hold⟩ := NonadditiveSingleWeight.local_tests X K k u l δ η hk hu hu1
    hK hl hl0 hl1 hδ hη hm hc hrad hsat
  let c := fun n => Real.exp (-ω n)
  have hc0 (n) : 0 ≤ c n := (Real.exp_pos _).le
  have hc1 (n) : c n ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hpos n).le)
  have hlimit : Tendsto c atTop (𝓝 1) := by
    simpa [c] using (Real.continuous_exp.tendsto _).comp hw.neg
  let E := fun n a => c n • P n a
  have tests (n) (a : (X n).Query) := he n a
  refine ⟨E,?_,?_⟩
  · intro n a
    have fixed := (X n).fixed_of_commutes a (P n a) (tests n a).2.2.2
    refine ⟨smul_nonneg (hc0 n) (tests n a).1,?_,?_,?_⟩
    · exact (smul_le_smul_of_nonneg_left (tests n a).2.1 (hc0 n)).trans (by
        simpa using smul_le_smul_of_nonneg_right (hc1 n) (Matrix.PosSemidef.one.nonneg (n := (X n).d) (𝕜 := ℂ)))
    · change ((X n).extendedChannel a).linearMap (c n • P n a)=_
      rw [LinearMap.map_smul_of_tower]
      exact congrArg (fun V => c n • V) fixed
    · change ((X n).channel a.1).linearMap (c n • P n a) ≤ _
      rw [LinearMap.map_smul_of_tower]
      refine (smul_le_smul_of_nonneg_left (tests n a).2.2.1 (hc0 n)).trans_eq ?_
      rw [smul_smul, mul_left_comm,show c n * Real.exp (ω n) = 1 by simp [c,Real.exp_neg],mul_one]
  · let old := fun n => (X n).mean l (fun a => 1-(((X n).extra a).matrix*P n a).trace.re)
    let new := fun n => (X n).mean l (fun a => 1-(((X n).extra a).matrix*E n a).trace.re)
    have eq (n) : new n = (1-c n)*(∑ a, (X n).weight l a) + c n * old n := by
      change (∑ a, _ * (1-(_ * (c n • P n a)).trace.re)) = _ + _ * ∑ a, _ * (1 - _)
      rw [Finset.mul_sum, Finset.mul_sum, ←sum_add_distrib]
      apply sum_congr rfl
      intro a _
      simp only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    have small := (show Tendsto (fun n => 1-c n) atTop (𝓝 0) by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hlimit)
    have perturb : Tendsto (fun n => (1-c n)*(∑ a, (X n).weight l a)) atTop (𝓝 0) := by
      apply squeeze_zero _ _ small
      · exact fun n => mul_nonneg (sub_nonneg.mpr (hc1 n)) <| sum_nonneg fun a _ =>
          (X n).weight_nonneg l hl0.le hl1.le a
      · exact fun n => mul_le_of_le_one_right (sub_nonneg.mpr (hc1 n)) ((X n).weight_le_one l hl0.le hl1.le)
    change Tendsto new _ _
    rw [show new = _ from funext eq]
    simpa only [one_mul,zero_add] using perturb.add (hlimit.mul hold)

end Nonadditivity.SMPhysicalRows
