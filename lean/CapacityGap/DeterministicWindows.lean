import CapacityGap.SMBinWidth
import CapacityGap.LogRatio

/-! Finite spectral effects on the omitted coordinates. A sufficiently fine
finite offset grid gives the same rejection budget as continuous averaging. -/
noncomputable section
namespace Nonadditivity.DeterministicWindows

open Finset Entropy Affinity SMBinWidth
open scoped Matrix MatrixOrder ComplexOrder

private theorem abs_bound {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (x : ℝ) :
    |x| ≤ a + (200/a) * defect x := by
  have clip := clipped_sq x
  have positive : 0 ≤ defect x := by nlinarith only [clip, sq_nonneg (min |x| 1)]
  have hlog := Real.log_two_gt_d9
  have hxpos := abs_nonneg x
  have h : a*|x| ≤ a^2 + 200*defect x := by
    by_cases small : |x| ≤ 1
    · rw [min_eq_left small] at clip
      nlinarith only [clip,positive,sq_nonneg (|x|-a)]
    rw [min_eq_right (le_of_not_ge small),one_pow] at clip
    have ax := mul_le_mul_of_nonneg_right ha1 hxpos
    by_cases medium : |x| ≤ 6
    · nlinarith only [clip,ax,medium,sq_nonneg a]
    by_cases pos : 0 ≤ x
    · rw [abs_of_nonneg pos] at ax medium ⊢
      let y := Real.log 2*x/2
      have y0 : 0 ≤ y := by dsimp [y]; positivity
      have yx : x/3 ≤ y := by
        dsimp [y]
        nlinarith only [mul_nonneg (show 0 ≤ Real.log 2 - 2/3 by linarith only [hlog]) pos]
      have exp := pow_le_pow_left₀ (show 0 ≤ 1+y/2 by linarith only [y0]) (by linarith only [Real.add_one_le_exp (y/2)] : 1+y/2 ≤ Real.exp (y/2)) 2
      rw [← Real.exp_nat_mul, show (↑(2:ℕ):ℝ)*(y/2) = y by push_cast; ring] at exp
      change _ ≤ a^2 + 200*(Real.exp y - 1 - y)
      nlinarith only [exp,ax,yx,not_le.mp medium,sq_nonneg (y-1),sq_nonneg a]
    · rw [abs_of_neg (lt_of_not_ge pos)] at ax medium ⊢
      unfold defect
      have sign := mul_nonneg (show 0 ≤ Real.log 2 - 2/3 by linarith only [hlog]) (neg_nonneg.mpr (le_of_not_ge pos))
      nlinarith only [ax,not_le.mp medium,sign,(Real.exp_pos (Real.log 2*x/2)).le,sq_nonneg a]
  field_simp [ha.ne']
  nlinarith only [h]

variable {I d : Type*} [Fintype I] [Fintype d] [DecidableEq d]

/-- Expected absolute mismatch of the two physical spectra, in natural log
coordinates as required by the finite-window Kraus lemma. -/
theorem absolute_loss_of_sq {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i ≤ 1)
    (a b : I → DensityMatrix d) {K : ℝ} (hK : 0 < K)
    (dom : ∀ i, ∃ M : ℝ, (a i).matrix ≤ M • (b i).matrix)
    (small : ∑ i, w i * (Real.exp (-Real.log K/2) * Real.sqrt (collision (a i) (b i)) - 1 -
      (relativeEntropy (a i) (b i)-Real.log K)/2) ≤ u^2) :
    ∑ i, w i * FineWindow.logRatioLoss (a i) (b i) K ≤ 201*u := by
  let loss (i : I) := Real.exp (-Real.log K/2)*Real.sqrt (collision (a i) (b i))-1 -
    (relativeEntropy (a i) (b i)-Real.log K)/2
  have each (i : I) : FineWindow.logRatioLoss (a i) (b i) K ≤ u + (200/u)*loss i := by
    let μ := pairMass (a i) (b i)
    let ξ := mismatch (a i) (b i) K
    have mass (j) : 0 ≤ μ j := mul_nonneg ((a i).weights_nonneg _) (Complex.normSq_nonneg _)
    have total : ∑ j, μ j = 1 := by
      simp only [μ, pairMass, Fintype.sum_prod_type, ← Finset.mul_sum, mix_row, mul_one, DensityMatrix.weights_sum]
    have avg := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (abs_bound u0 u1 (ξ j)) (mass j)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul,
      mul_left_comm (μ _) (200/u), ← Finset.mul_sum] at avg
    have raw : FineWindow.logRatioLoss (a i) (b i) K ≤ ∑ j, μ j * |ξ j| := by
      rw [FineWindow.logRatioLoss,Fintype.sum_prod_type]
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro k _
      by_cases zero : (a i).weights j = 0
      · simp [μ,pairMass,zero]
      dsimp only [μ,pairMass,ξ,mismatch]
      apply mul_le_mul_of_nonneg_left _ (mass (j,k))
      rw [Real.log_div zero hK.ne',abs_div,abs_of_pos (Real.log_pos one_lt_two),
        show Real.log ((a i).weights j)-Real.log K-Real.log ((b i).weights k) =
          Real.log ((a i).weights j)-Real.log ((b i).weights k)-Real.log K by ring]
      exact le_div_self (abs_nonneg _) (Real.log_pos one_lt_two) (by linarith only [Real.log_two_lt_d9])
    apply (raw.trans avg).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_left (spectral_defect _ _ _ (dom i).choose_spec)
      (div_nonneg (by norm_num) u0.le)) _
  have avg := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (hw i)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    mul_left_comm (w _) (200/u), ← Finset.mul_sum] at avg
  change (∑ i, w i * loss i) ≤ _ at small
  have K' := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 200/u)
  have scale : (200/u)*u^2 = 200*u := by field_simp
  rw [scale] at K'
  change _ ≤ 201*u
  linarith only [avg,K',mul_le_mul_of_nonneg_right hn u0.le]

theorem absolute_loss {p : ℕ} (hp : 2 ≤ p)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i ≤ 1)
    (a b : I → DensityMatrix d) {K : ℝ} (hK : 0 < K)
    (dom : ∀ i, ∃ M : ℝ, (a i).matrix ≤ M • (b i).matrix)
    (small : ∑ i, w i * (Real.exp (-Real.log K/2) * Real.sqrt (collision (a i) (b i)) - 1 -
      (relativeEntropy (a i) (b i)-Real.log K)/2) ≤ ((p:ℝ)^62)⁻¹) :
    ∑ i, w i * FineWindow.logRatioLoss (a i) (b i) K ≤ 201*((p:ℝ)^31)⁻¹ := by
  have pp : (2:ℝ) ≤ p := by exact_mod_cast hp
  let u := ((p:ℝ)^31)⁻¹
  have u0 : 0 < u := by dsimp [u]; positivity
  have u1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : (1:ℝ) ≤ p))
  apply absolute_loss_of_sq u0 u1 w hw hn a b hK dom
  simpa only [u, inv_pow, ← pow_mul] using small

/-- Physical binned effects for every restored-coordinate state. The cap on
the masked expectation and the rejection estimate both concern the same tags.
Scaling the effects by exp(-ω) removes the slack from the cap. -/
theorem window_effects {p : ℕ} (hp : 1000 ≤ p) {J : Type*} [Fintype J]
    (T : I → Channels.KrausChannel d d J) (a : I → DensityMatrix d)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i ≤ 1)
    {K : ℝ} (hK : 1 ≤ K)
    (fix : ∀ i k, Commute ((T i).output (a i)).matrix ((T i).kraus k))
    (dom : ∀ i, ∃ M : ℝ, (a i).matrix ≤ M • ((T i).output (a i)).matrix)
    (small : ∑ i, w i * (Real.exp (-Real.log K/2) * Real.sqrt (collision (a i) ((T i).output (a i))) - 1 -
      (relativeEntropy (a i) ((T i).output (a i))-Real.log K)/2) ≤ ((p:ℝ)^62)⁻¹) :
    let ω := ((p:ℝ)^15)⁻¹
    ∃ (n : I → ℕ) (τ υ : ∀ i, ℝ → Option (Fin (n i))),
      let P := fun i => binnedEffect (a i) ((T i).output (a i)) (τ i) (υ i)
      (∀ i, 0 ≤ P i ∧ P i ≤ 1 ∧ (T i).map (P i) ≤ (K⁻¹*Real.exp ω) • (1 : Matrix d d ℂ)) ∧
      (∑ i, w i*(1-((a i).matrix*P i).trace.re)) ≤ ω := by
  intro ω
  have pp : (1000:ℝ) ≤ p := by exact_mod_cast hp
  have ppos : (0:ℝ) < p := by linarith
  have loss := absolute_loss (by omega : 2 ≤ p) w hw hn a (fun i => (T i).output (a i))
    (zero_lt_one.trans_le hK) dom small
  let q := p^16
  let σ := ((p:ℝ)^31)⁻¹
  have qpos : 0 < q := pow_pos (by omega : 0 < p) _
  have σpos : 0 < σ := by dsimp [σ]; positivity
  have step : (q:ℝ)*σ = ω := by
    dsimp [q,σ,ω]
    push_cast
    rw [show (31:ℕ)=15+16 by decide,pow_add,mul_inv]
    field_simp
  choose M hM using dom
  obtain ⟨n,τ,υ,e,reject⟩ := FineWindow.mean_window_test (fun _ : I => d) (fun _ => J)
    T a K σ q hK σpos qpos fix hM w hw hn
  rw [step] at e reject
  refine ⟨n,τ,υ,e,reject.trans ?_⟩
  apply (add_le_add_right (mul_le_mul_of_nonneg_left loss (by dsimp [ω]; positivity : 0 ≤ 2/ω)) _).trans
  dsimp [ω,q]
  push_cast
  rw [show (31:ℕ)=15+16 by decide, pow_add, show (16:ℕ)=15+1 by decide, pow_add, pow_one]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr pp) (pow_pos ppos 15).le, pow_pos ppos 15]

end Nonadditivity.DeterministicWindows
