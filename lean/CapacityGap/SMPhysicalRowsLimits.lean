import CapacityGap.SMPhysicalRowsBudget
import CapacityGap.SMPhysicalRowsAcceptance

/-! Limit estimates for the physical secants at a fixed prime. The secant width
is the square root of the total contact slack. -/
noncomputable section
namespace Nonadditivity.SMPhysicalRows
open Filter Topology

theorem secant_limits {p : ℕ} (Q : QualitativeParameters.Bounds p) (big : 10^8≤Q.L)
    (δ η r old : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) (ho : Tendsto old atTop (𝓝 0))
    (pos : ∀ i, 0 < δ i+η i) :
    let t := 15/Q.L
    let z := fun i => Real.sqrt (δ i+η i)
    (∀ᶠ i in atTop, 0<z i ∧ z i<Q.l) ∧
    (∀ a < t*(1-Q.l)*Q.theta, ∀ᶠ i in atTop,
      a ≤ wordBound Q.l t Q.theta Q.L (δ i) (η i) (r i) (z i)) ∧
    (∀ a > Real.log 2.03, ∀ᶠ i in atTop, ShortfallBudget.memoryBound Q.l Q.theta Q.L
      (Real.log (1+Q.k*Q.u^2)) (δ i) (r i) ≤ a) ∧
    (∀ a > 1-Real.exp (-(9*t)), ∀ᶠ i in atTop,
      rejectionBound Q.theta (centerBound Q.l t Q.theta Q.L (δ i) (η i) (r i) (z i))
        (old i) ≤ a) := by
  intro t z
  have lp : 0<Q.L := by linarith only [big]
  have tp : 0<t := div_pos (by norm_num) lp
  have l0 : 0<Q.l := by linarith only [Q.retention_lo]
  have lc : 0<1-Q.l := by linarith only [Q.retention_hi]
  have zd : Tendsto z atTop (𝓝 0) := by
    simpa only [add_zero,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto _).comp (hδ.add hη)
  have zp (i) : 0<z i := Real.sqrt_pos.mpr (pos i)
  have zsim (i) : (δ i+η i)/z i=z i := (div_eq_iff (zp i).ne').2 <| by
    simpa [z,pow_two] using (Real.sq_sqrt (pos i).le).symm
  have slope : Tendsto (fun i => slopeError Q.l (δ i) (η i) (z i)) atTop (𝓝 0) := by
    simp_rw [slopeError,zsim]
    simpa only [zero_div,add_zero] using zd.add (zd.div_const (Q.l*(1-Q.l)))
  let x := fun i => (slopeError Q.l (δ i) (η i) (z i), δ i, η i, r i, old i)
  have hx : Tendsto x atTop (𝓝 (0,0,0,0,0)) :=
    slope.prodMk_nhds (hδ.prodMk_nhds (hη.prodMk_nhds (hr.prodMk_nhds ho)))
  let W : ℝ×ℝ×ℝ×ℝ×ℝ → ℝ := fun ⟨s, _, _, r, _⟩ => (1-Q.l)*t*(Q.theta-s)-r*Q.L
  let M : ℝ×ℝ×ℝ×ℝ×ℝ → ℝ := fun ⟨_,δ,_,r,_⟩ => ShortfallBudget.memoryBound Q.l Q.theta Q.L (Real.log (1+Q.k*Q.u^2)) δ r
  let E : ℝ×ℝ×ℝ×ℝ×ℝ → ℝ := fun ⟨s,δ,η,r,old⟩ => rejectionBound Q.theta
    ((1-t)*((1-Q.l)*s+4*(1-Q.l)*t/Q.l+(δ+η)/t+r*(Q.L/t+Q.theta))) old
  have cw : Continuous W := by dsimp only [W]; fun_prop
  have cm : Continuous M := by dsimp only [M,ShortfallBudget.memoryBound]; fun_prop
  have ce : Continuous E := by dsimp only [E,rejectionBound]; fun_prop
  have w0 : W (0,0,0,0,0) = t*(1-Q.l)*Q.theta := by dsimp only [W]; ring
  have m0 : M (0,0,0,0,0) ≤ Real.log 2.03 := by
    simp only [M,ShortfallBudget.memoryBound,mul_zero,zero_mul,add_zero]
    have pos : 0 < 1+Q.k*Q.u^2 := by nlinarith [mul_nonneg Q.kpos.le (sq_nonneg Q.u)]
    have bound := Real.log_le_log pos (show 1+Q.k*Q.u^2 ≤ 2.03 by linarith only [Q.moment_weight])
    linarith only [bound,mul_nonpos_of_nonneg_of_nonpos l0.le (by linarith only [Q.rate] : Q.L-2*Q.theta≤0)]
  have e0 : E (0,0,0,0,0) ≤ 1-Real.exp (-(9*t)) := by
    simp only [E,rejectionBound,mul_zero,zero_div,zero_mul,add_zero,Real.sqrt_zero,zero_add]
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    refine (mul_le_of_le_one_left (by positivity) (by linarith only [tp])).trans ?_
    apply (div_le_iff₀ l0).2
    nlinarith only [mul_nonneg tp.le (by linarith only [Q.retention_lo] : 0≤13*Q.l-4)]
  refine ⟨(zd.eventually_lt_const l0).mono (fun i hi => ⟨zp i,hi⟩), ?_, ?_, ?_⟩
  · intro a ha
    exact (((cw.tendsto _).comp hx).eventually_const_lt (w0.symm ▸ ha)).mono fun _ h => h.le
  · intro a ha
    exact (((cm.tendsto _).comp hx).eventually_lt_const (m0.trans_lt ha)).mono fun _ h => h.le
  · intro a ha
    exact (((ce.tendsto _).comp hx).eventually_lt_const (e0.trans_lt ha)).mono fun _ h => h.le

end Nonadditivity.SMPhysicalRows
