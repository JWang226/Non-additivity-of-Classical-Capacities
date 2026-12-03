import CapacityGap.SprinkledTrials
import CapacityGap.PhysicalExceptional

/-! A uniform fixed-chart margin follows from the finite inequalities even
when witnesses to failure select an unbounded number of tensor copies. -/
noncomputable section
namespace Nonadditivity.ShortfallLimit
open Filter Topology QualitativeParameters ShortfallBudget LocalChart PhysicalExceptional
open scoped Classical Matrix MatrixOrder ComplexOrder

def atom (p : ℕ) := (Real.log 2/3)*(200*SprinkledTrials.wordBound p)
def bad {p g : ℕ} [Fact p.Prime] (A : Chart p g) (n : ℕ) (l t : ℝ) :=
  RegularMasks.joint l t (fun b c : Fin (n*(2*g^2)) → Bool =>
    ((SprinkledRecovery.regularBlocks A.recoveryFrame b c)ᶜ.card:ℝ))/(n:ℝ)

/-- The exact normalized inequality to which the cofinal argument is applied. -/
def Room {p g : ℕ} [Fact p.Prime] (A : Chart p g) (n : ℕ) (P : Bounds p) (δ ω old : ℝ) :=
  let t := 15/P.L
  let η := UniformRadial.slack p g
  let r := 1/(g:ℝ)
  wordBound P.l t P.theta P.L δ η r/3 ≤
    memoryBound P.l P.theta P.L (Real.log (1+P.k*P.u^2)) δ r +
    (atom p/((2*g^2:ℕ):ℝ)+((78:ℝ)/10/P.L)*(ω+Real.log 2)+
       49*errorBound ω P.theta (centerBound P.l t P.theta P.L δ η r) ((1-t)*old)+
       bad A n P.l t*(P.L/3))

theorem excluded {p : ℕ} [Fact p.Prime] (P : Bounds p) (big : 10^8≤P.L)
    (g n : ℕ → ℕ) (A : ∀ i,Chart p (g i)) (hg : ∀ i,i+1≤g i) (hn : ∀ i,0<n i)
    (δ ω old : ℕ → ℝ) (hd : Tendsto δ atTop (𝓝 0)) (hw : Tendsto ω atTop (𝓝 0))
    (ho : Tendsto old atTop (𝓝 0)) (book : ∀ i, Room (A i) (n i) P (δ i) (ω i) (old i)) : False := by
  let t := 15/P.L
  let a := (78:ℝ)/10/P.L
  let η := fun i => UniformRadial.slack p (g i)
  let r := fun i => 1/(g i:ℝ)
  have gg : Tendsto g atTop atTop := tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hg i)) tendsto_id
  have he : Tendsto η atTop (𝓝 0) := (UniformRadial.slack_tendsto p).comp gg
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp gg
  have ho' : Tendsto (fun i => (1-t)*old i) atTop (𝓝 0) := by simpa using ho.const_mul (1-t)
  have budget := ShortfallBudget.eventual P big δ η r ω (fun i => (1-t)*old i) hd he hr hw ho'
  have atoms := (tendsto_const_div_atTop_nhds_zero_nat (atom p)).comp (cofinal_dimension g hg)
  have ex : Tendsto (fun i => bad (A i) (n i) P.l t) atTop (𝓝 0) := by
    dsimp only [bad,t]
    rw [P.L_eq]
    exact cofinal g n A hg hn P.l P.retention_lo P.retention_hi (P.L_eq ▸ big)
  have waste : Tendsto (fun i => atom p/((2*(g i)^2:ℕ):ℝ) + bad (A i) (n i) P.l t*(P.L/3))
      atTop (𝓝 0) := by simpa using atoms.add (ex.mul_const (P.L/3))
  have Lpos : 0<P.L := by linarith
  have nonneg : 0≤a := by dsimp [a]; positivity
  have upper : a≤0.008 := (div_le_iff₀ Lpos).2 (by linarith)
  have small : (0 : ℝ) < 0.01 := by norm_num
  obtain ⟨i, ⟨word, memory, error⟩, hω, hcost⟩ :=
    (budget.and ((hw.eventually_lt_const small).and (waste.eventually_lt_const small))).exists
  apply MemoryBudget.impossible memory word error upper hcost.le hω.le nonneg
  have room := book i
  dsimp only [Room] at room
  dsimp only [t, η, r, a]
  linarith only [room]

/-- Tests and contact functions use precisely the same trial. -/
def TrialRoom {p : ℕ} [Fact p.Prime] (P : Bounds p) :=
  ∀ (g : ℕ) (hg : 0<g) (A : Chart p g) (s : Trial A) (δ ω : ℝ)
    (R : (s.block hg).Query → (s.block hg).mat),
    let X := s.block hg
    let K := 1+((p:ℝ)-1)*P.u
    (((s.copies+1)*(2*g^2):ℕ):ℝ)*(P.l*P.theta-Real.log (1+P.k*P.u^2)/2-δ) ≤
      A.meanDeficit s.copies s.state P.l →
    0≤ω →
    (∀ q,0≤R q ∧ R q≤1 ∧ (X.extendedChannel q).map (R q)=R q ∧
      (X.channel q.1).map (R q)≤(K⁻¹*Real.exp ω) • (1:X.mat)) →
    Room A (s.copies+1) P δ ω (X.mean P.l (fun q => 1-((X.extra q).matrix*R q).trace.re))

theorem uniform {p : ℕ} [Fact p.Prime] (P : Bounds p) (big : 10^8≤P.L) (physical : TrialRoom P)
    (A : ∀ j,Chart p (j+1)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ j : ℕ in atTop, (A j).shortfall P.l
      (P.l*P.theta-Real.log (1+P.k*P.u^2)/2) ε := by
  by_contra off
  obtain ⟨j,s,ge,_,hs⟩ := cofinal_witness A _ _ off
  let K := 1+((p:ℝ)-1)*P.u
  have logK : Real.log K=P.theta := by
    dsimp [K]
    rw [←P.k_eq,P.ratio,P.theta_eq]
  have hh : P.l=P.u*K/(1+((p:ℝ)-1)*P.u^2) := by
    simpa only [K, ←P.k_eq] using P.contact
  have lo : 0<P.l := by linarith only [P.retention_lo]
  have hi : P.l<1 := by linarith only [P.retention_hi]
  obtain ⟨ω, R, _, hw, pos, eff, oldlim⟩ := physical_tests A j ge s K P.u P.l
    P.u_pos P.u_lt_one rfl hh lo hi (fun i => by simpa only [logK, ←P.k_eq] using (hs i).le)
  exact excluded P big (fun i => j i+1) (fun i => (s i).copies+1) (fun i => A (j i))
    (fun i => Nat.succ_le_succ (ge i)) (fun _ => Nat.succ_pos _) (fun i : ℕ => 1/((i:ℝ)+1)) ω _
    tendsto_one_div_add_atTop_nhds_zero_nat hw oldlim
    (fun i => physical _ (Nat.succ_pos _) _ (s i) _ (ω i) (R i) (hs i).le (pos i).le (eff i))

end Nonadditivity.ShortfallLimit
