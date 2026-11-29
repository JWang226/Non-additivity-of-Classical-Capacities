import CapacityGap.MemoryBudget
import CapacityGap.QualitativeParameters

/-! Numerical comparison at the contact tilt, uniform in the number of copies.
The limits here only run over charts at a single fixed prime. -/
noncomputable section
namespace Nonadditivity.ShortfallBudget
open Filter Topology QualitativeParameters

def width : ℝ := 1/100000
def slopeError (l δ η : ℝ) := (δ+η)/width + width/(l*(1-l))
def wordBound (l t θ L δ η r : ℝ) := (1-l)*t*(θ-slopeError l δ η)-r*L
def memoryBound (l θ L D δ r : ℝ) := l*(L-2*θ)+D+2*δ+r*L
def centerBound (l t θ L δ η r : ℝ) :=
  (1-t)*((1-l)*slopeError l δ η+4*(1-l)*t/l+(δ+η)/t+r*(L/t+θ))
def errorBound (ω θ center old : ℝ) :=
  (1-Real.exp (-ω))+Real.exp (-ω)*center+4*Real.exp (θ-ω)*Real.sqrt old

theorem limits {p : ℕ} (P : Bounds p) (big : 10^8 ≤ P.L) :
    let l := P.l
    let t := 15/P.L
    let θ := P.theta
    let D := Real.log (1+P.k*P.u^2)
    3.65 < wordBound l t θ P.L 0 0 0 ∧
    memoryBound l θ P.L D 0 0 < 0.72 ∧
    errorBound 0 θ (centerBound l t θ P.L 0 0 0) 0 < 0.004 := by
  dsimp only
  let l := P.l
  let t := 15/P.L
  have Lpos : 0<P.L := by linarith
  have tpos : 0<t := div_pos (by norm_num) Lpos
  have tsmall : t≤0.000001 := (div_le_iff₀ Lpos).2 (by linarith)
  have cancel : t*P.L=15 := div_mul_cancel₀ _ Lpos.ne'
  have lo : 0.49≤l := P.retention_lo
  have hi : l≤0.51 := P.retention_hi
  have lpos : 0<l := by linarith
  have l1 : 0<1-l := by linarith
  have prod : 0.24 ≤ l*(1-l) := by
    nlinarith only [mul_nonneg (by linarith : 0≤l-0.49) (by linarith : 0≤0.51-l)]
  have err : slopeError l 0 0 ≤ 0.0001 := by
    simp only [slopeError,zero_add,zero_div]
    exact (div_le_iff₀ (mul_pos lpos l1)).2 (by unfold width; linarith)
  have err0 : 0≤slopeError l 0 0 := by unfold slopeError width; positivity
  have floor : 7.5 ≤ t*P.theta := by linarith only [mul_le_mul_of_nonneg_left P.rate tpos.le,cancel]
  have eprod := mul_le_mul tsmall err err0 (by norm_num)
  have word : 3.65 < wordBound l t P.theta P.L 0 0 0 := by
    simp only [wordBound,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left (show 7.499 ≤ t*(P.theta-slopeError l 0 0) by
      nlinarith only [floor,eprod]) l1.le,hi]
  have mem : memoryBound l P.theta P.L (Real.log (1+P.k*P.u^2)) 0 0 < 0.72 := by
    dsimp [memoryBound]
    linarith only [mul_nonpos_of_nonneg_of_nonpos lpos.le (by linarith only [P.rate] : P.L-2*P.theta≤0),P.ceiling]
  have ratio : 4*(1-l)*t/l ≤ 0.00001 := by
    apply (div_le_iff₀ lpos).2
    have q := mul_le_mul_of_nonneg_right (show 1-l≤0.51 by linarith) tpos.le
    linarith only [q,tsmall,lo]
  have ea := mul_le_mul (show 1-l≤0.51 by linarith) err err0 (by norm_num)
  have upper : centerBound l t P.theta P.L 0 0 0 < 0.004 := by
    simp only [centerBound, zero_div, zero_mul, add_zero]
    have nonneg : 0≤(1-l)*slopeError l 0 0+4*(1-l)*t/l := by positivity
    linarith only [mul_le_mul_of_nonneg_right (show 1-t≤1 by linarith) nonneg,ea,ratio]
  exact ⟨word,mem,by simpa [errorBound] using upper⟩

/-- All three thresholds hold eventually for any cofinal sequence whose
relative completion cost, contact error, radial slack and original test
rejection go to zero, even if its blocklength grows without bound. -/
theorem eventual {p : ℕ} (P : Bounds p) (big : 10^8≤P.L)
    (δ η r ω old : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0)) (hw : Tendsto ω atTop (𝓝 0)) (ho : Tendsto old atTop (𝓝 0)) :
    let t := 15/P.L
    ∀ᶠ i in atTop,
      3.65 ≤ wordBound P.l t P.theta P.L (δ i) (η i) (r i) ∧
      memoryBound P.l P.theta P.L (Real.log (1+P.k*P.u^2)) (δ i) (r i) ≤ 0.72 ∧
      errorBound (ω i) P.theta (centerBound P.l t P.theta P.L (δ i) (η i) (r i)) (old i) ≤ 0.004 := by
  intro t
  have lim := limits P big
  let x : ℕ → ℝ × ℝ × ℝ × ℝ × ℝ := fun i => (δ i,η i,r i,ω i,old i)
  have hx : Tendsto x atTop (𝓝 (0,0,0,0,0)) := hδ.prodMk_nhds (hη.prodMk_nhds (hr.prodMk_nhds (hw.prodMk_nhds ho)))
  let W : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun ⟨δ, η, r, _, _⟩ =>
    wordBound P.l t P.theta P.L δ η r
  let M : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun ⟨δ, _, r, _, _⟩ =>
    memoryBound P.l P.theta P.L (Real.log (1+P.k*P.u^2)) δ r
  let E : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun ⟨δ, η, r, ω, old⟩ =>
    errorBound ω P.theta (centerBound P.l t P.theta P.L δ η r) old
  have cw : Continuous W := by unfold W wordBound slopeError; fun_prop
  have cm : Continuous M := by unfold M memoryBound; fun_prop
  have ce : Continuous E := by unfold E errorBound centerBound slopeError; fun_prop
  filter_upwards [((cw.tendsto _).comp hx).eventually_const_lt lim.1,
    ((cm.tendsto _).comp hx).eventually_lt_const lim.2.1,
    ((ce.tendsto _).comp hx).eventually_lt_const lim.2.2] with i w m e
  exact ⟨w.le,m.le,e.le⟩

end Nonadditivity.ShortfallBudget
