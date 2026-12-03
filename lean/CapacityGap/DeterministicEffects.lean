import CapacityGap.DeterministicWindows
import CapacityGap.DeterministicContact
import CapacityGap.SMPhysicalRowsTests

/-! Actual packed tests for any completed-mask block satisfying the finite
moment, near-saturation and completion estimates. -/
noncomputable section
namespace Nonadditivity.DeterministicContact
open LocalTests QualitativeParameters NonadditiveSingleWeight Affinity Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

theorem packed_effects {p : ℕ} [Fact p.Prime] (Q : Bounds p) (big : 10^8 ≤ Q.L)
    (X : Block p) {η δ : ℝ} (hrad : radialAt X Q.k Q.u η)
    (near : X.saturated Q.k Q.u Q.l (1+Q.k*Q.u) δ)
    (slack : η+δ ≤ 2*((p:ℝ)^128)⁻¹)
    (comp : X.completionRate Q.l ≤ ((p:ℝ)^2048)⁻¹)
    (dim : (X.m:ℝ)⁻¹ ≤ ((p:ℝ)^4096)⁻¹) :
    let K := 1+Q.k*Q.u
    ∃ E : X.Query → X.mat,
      (∀ i, 0 ≤ E i ∧ E i ≤ 1 ∧ (X.extendedChannel i).map (E i) = E i ∧
        (X.channel i.1).map (E i) ≤ K⁻¹ • (1:X.mat)) ∧
      X.mean Q.l (fun i => 1-((X.extra i).matrix*E i).trace.re) ≤ 2*((p:ℝ)^15)⁻¹ := by
  intro K
  let s := ((p:ℝ)^64)⁻¹
  let ω := ((p:ℝ)^15)⁻¹
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : (1000:ℝ) ≤ p := by rw [Q.L_eq] at big; linarith only [big,Real.log_le_sub_one_of_pos pp]
  have hp : 1000 ≤ p := by exact_mod_cast huge
  have hl : 0 ≤ Q.l := by linarith only [Q.retention_lo]
  have hl1 : Q.l ≤ 1 := by linarith only [Q.retention_hi]
  have s0 : 0 < s := by dsimp [s]; positivity
  have s1 : s ≤ 0.01 := by
    apply le_trans (inv_anti₀ pp ((pow_one (p:ℝ)).symm.le.trans
      (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p) (by decide : 1 ≤ 64))))
    rw [inv_le_comm₀ pp (by norm_num)]
    norm_num
    linarith
  have qpos : 0 < p^128 := pow_pos (Fact.out : p.Prime).pos _
  have compPos := X.completion_nonneg _ hl hl1
  obtain ⟨lin,majorant⟩ := finite_major Q big slack compPos comp dim
  have defect := (finite_defect X qpos Q.kpos.le Q.u_pos Q.u_lt_one
    (by linarith only [Q.retention_lo]) (by linarith only [Q.retention_hi]) rfl Q.contact
    s0 (by linarith only [Q.retention_lo,s1]) (by linarith only [s1]) hrad near lin).trans majorant
  let w := X.weight Q.l
  have hw := X.weight_nonneg Q.l hl hl1
  have sum := X.weight_le_one Q.l hl hl1
  have K1 : 1 ≤ K := by dsimp [K]; linarith only [mul_nonneg Q.kpos.le Q.u_pos.le]
  have K0 := zero_lt_one.trans_le K1
  have rem : ∑ i, w i*(Real.exp (-Real.log K/2)*Real.sqrt (collision (X.extra i) (X.core i.1))-1-
      (relativeEntropy (X.extra i) (X.core i.1)-Real.log K)/2) ≤ ((p:ℝ)^62)⁻¹ := by
    have each (i : X.Query) :
        Real.exp (-Real.log K/2)*Real.sqrt (collision (X.extra i) (X.core i.1))-1-
          (relativeEntropy (X.extra i) (X.core i.1)-Real.log K)/2 ≤
        (collision (X.extra i) (X.core i.1)/K-1-(relativeEntropy (X.extra i) (X.core i.1)-Real.log K))/2 := by
      let G := collision (X.extra i) (X.core i.1)
      have pos : 0 < Real.sqrt G := (Real.exp_pos _).trans_le
        ((positive_half_jensen _ _).trans (positive_half_collision _ _ (X.dominate i)))
      let z := Real.exp (-Real.log K/2)*Real.sqrt G
      have eq : z^2 = G/K := by
        dsimp only [z]
        rw [mul_pow,Real.exp_half,Real.exp_neg,Real.exp_log K0,Real.sqrt_inv,inv_pow,
          Real.sq_sqrt K0.le,Real.sq_sqrt (Real.sqrt_pos.mp pos).le,← div_eq_inv_mul]
      change z-1-_ ≤ (G/K-1-_)/2
      nlinarith only [eq,sq_nonneg (z-1)]
    have avg := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (hw i)
    simp only [← mul_div_assoc,← Finset.sum_div] at avg
    change X.mean Q.l _ ≤ _ at defect
    dsimp only [Block.mean] at defect
    exact avg.trans (by dsimp [w,K]; linarith only [defect,inv_pos.mpr (pow_pos pp 62)])
  have orig := DeterministicWindows.absolute_loss (by omega : 2 ≤ p) w hw sum X.extra (fun i => X.core i.1)
    K0 (fun i => ⟨_, X.dominate i⟩) rem
  have widthPos : 0 < ω := by dsimp [ω]; positivity
  obtain ⟨P,properties,reject⟩ := X.finite_tests K Q.l ω (p^16) K1 hl hl1 widthPos (pow_pos (Fact.out : p.Prime).pos _)
  have rej : X.mean Q.l (fun i => 1-((X.extra i).matrix*P i).trace.re) ≤ ω := by
    apply reject.trans
    apply (add_le_add_right (mul_le_mul_of_nonneg_left orig (by positivity : 0 ≤ 2/ω)) _).trans
    dsimp [ω]
    push_cast
    rw [show (31:ℕ)=15+16 by decide, pow_add, show (16:ℕ)=15+1 by decide, pow_add, pow_one]
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr huge) (pow_pos pp 15).le, pow_pos pp 15]
  let c := Real.exp (-ω)
  have c0 : 0 ≤ c := (Real.exp_pos _).le
  have c1 : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr widthPos.le)
  refine ⟨fun i => c • P i, ?_, ?_⟩
  · intro i
    have h := properties i
    refine ⟨smul_nonneg c0 h.1, ?_, ?_, ?_⟩
    · exact (smul_le_smul_of_nonneg_left h.2.1 c0).trans
        (by simpa using smul_le_smul_of_nonneg_right c1 (Matrix.PosSemidef.one.nonneg (n := X.d) (𝕜 := ℂ)))
    · change (X.extendedChannel i).linearMap (c • P i) = _
      rw [LinearMap.map_smul_of_tower]
      exact congrArg (fun V => c • V) (X.fixed_of_commutes i _ h.2.2.2)
    · change (X.channel i.1).linearMap (c • P i) ≤ _
      rw [LinearMap.map_smul_of_tower]
      apply (smul_le_smul_of_nonneg_left h.2.2.1 c0).trans_eq
      rw [smul_smul,mul_left_comm,show c*Real.exp ω=1 by simp [c,Real.exp_neg],mul_one]
  · let old := X.mean Q.l (fun i => 1-((X.extra i).matrix*P i).trace.re)
    have eq : X.mean Q.l (fun i => 1-((X.extra i).matrix*(c • P i)).trace.re) =
        (1-c)*(∑ i, w i)+c*old := by
      change (∑ i, _ * (1-(_ * (c • P i)).trace.re)) = _ + _ * ∑ i, _ * (1 - _)
      rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [w]
      simp only [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    rw [eq]
    have perturb := mul_le_of_le_one_right (sub_nonneg.mpr c1) sum
    have bound := (mul_le_mul_of_nonneg_left rej c0).trans (mul_le_of_le_one_left widthPos.le c1)
    change c*old ≤ ω at bound
    have lin := Real.add_one_le_exp (-ω)
    change _ ≤ 2*ω
    change -ω+1 ≤ c at lin
    linarith only [bound,perturb,lin]

end Nonadditivity.DeterministicContact
