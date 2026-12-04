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
    (slack : η+δ ≤ 2*((p:ℝ)^12)⁻¹)
    (comp : X.completionRate Q.l ≤ ((p:ℝ)^64)⁻¹)
    (dim : (X.m:ℝ)⁻¹ ≤ ((p:ℝ)^128)⁻¹) :
    let K := 1+Q.k*Q.u
    ∃ E : X.Query → X.mat,
      (∀ i, 0 ≤ E i ∧ E i ≤ 1 ∧ (X.extendedChannel i).map (E i) = E i ∧
        (X.channel i.1).map (E i) ≤ K⁻¹ • (1:X.mat)) ∧
      X.mean Q.l (fun i => 1-((X.extra i).matrix*E i).trace.re) ≤ 2*(spectralScale p ^ 24)⁻¹ := by
  intro K
  let s := ((p:ℝ)^6)⁻¹
  let ω := (spectralScale p ^ 24)⁻¹
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : (1000:ℝ) ≤ p := by rw [Q.L_eq] at big; linarith only [big,Real.log_le_sub_one_of_pos pp]
  have hp : 1000 ≤ p := by exact_mod_cast huge
  have hl : 0 ≤ Q.l := by linarith only [Q.retention_lo]
  have hl1 : Q.l ≤ 1 := by linarith only [Q.retention_hi]
  have s0 : 0 < s := by dsimp [s]; positivity
  have s1 : s ≤ 0.01 := by
    apply le_trans (inv_anti₀ pp ((pow_one (p:ℝ)).symm.le.trans
      (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p) (by decide : 1 ≤ 6))))
    rw [inv_le_comm₀ pp (by norm_num)]
    norm_num
    linarith
  have qpos : 0 < p^12 := pow_pos (Fact.out : p.Prime).pos _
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
      (relativeEntropy (X.extra i) (X.core i.1)-Real.log K)/2) ≤ (spectralScale p ^ 98)⁻¹ := by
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
    exact avg.trans (by dsimp [w,K]; linarith only [defect,inv_pos.mpr (pow_pos (scale_pos p) 98)])
  let a := spectralScale p
  have a0 : 0 < a := scale_pos p
  have large : 1000 ≤ a := scale_large (Q.L_eq ▸ big)
  have a1 : 1 ≤ a := by linarith
  have pow20 : a^20 = (p:ℝ) := scale_pow (Fact.out : p.Prime).pos
  have mismatch := DeterministicWindows.absolute_loss_of_sq
    (u := (a^49)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ a1))
    w hw sum X.extra (fun i => X.core i.1) K0 (fun i => ⟨_, X.dominate i⟩)
    (by simpa only [inv_pow, ← pow_mul] using rem)
  have widthPos : 0 < ω := inv_pos.mpr (pow_pos a0 24)
  obtain ⟨P,properties,reject⟩ := X.finite_tests K Q.l ω (p^2) K1 hl hl1 widthPos (pow_pos (Fact.out : p.Prime).pos _)
  have rej : X.mean Q.l (fun i => 1-((X.extra i).matrix*P i).trace.re) ≤ ω := by
    apply reject.trans
    apply (add_le_add_right (mul_le_mul_of_nonneg_left mismatch (by positivity : 0 ≤ 2/ω)) _).trans
    rw [add_comm]
    change 2/(a^24)⁻¹*(201*(a^49)⁻¹)+2/((p^2:ℕ):ℝ) ≤ (a^24)⁻¹
    rw [Nat.cast_pow, ←pow20]
    have cancel : 2/(a^24)⁻¹*(201*(a^49)⁻¹) = 402/a^25 := by field_simp; norm_num
    rw [cancel, ←pow_mul]
    have grid : 2/a^(20*2) ≤ 2/a^25 := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ a1 (by decide))
    apply (add_le_add_right grid _).trans
    rw [←add_div, div_le_iff₀ (pow_pos a0 25),pow_succ a 24,inv_mul_cancel_left₀ (pow_ne_zero 24 a0.ne')]
    linarith only [large]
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
