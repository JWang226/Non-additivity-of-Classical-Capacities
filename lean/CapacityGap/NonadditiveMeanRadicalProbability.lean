import CapacityGap.CommonForm
import CapacityGap.NonadditiveMeanCore
import CapacityGap.TrialBounds

/-! The one-use mean-radical predicate of admissibility holds with probability
tending to one, along all dimensions and uniformly in the Bernoulli density. -/

noncomputable section
namespace Nonadditivity.NonadditiveMeanRadicalProbability
open Finset Filter RandomForm
open scoped Classical Topology

abbrev Forms (p m : ℕ) := UpperPairs (Fin m) → ZMod p

/-- The Bernoulli mean of the radical dimension in its supported vector space. -/
def meanRadical {p m : ℕ} [Fact p.Prime] (J : Forms p m) (l : ℝ) : ℝ :=
  MaskDerivative.mean (fun b => (Module.finrank (ZMod p) (CoreCompletion.radical
    (ChartCore.matrix J).toBilin' (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m))
      (Collision.trueSites b))) : ℝ)) l

/-- All forms satisfying the manuscript's expected-radical bound. -/
def good (p m : ℕ) [Fact p.Prime] (l : ℝ) : Finset (Forms p m) :=
  univ.filter fun J => meanRadical J l ≤ Real.sqrt m

/-- Probability, in the uniform law on all alternating forms, that the
mean-radical predicate fails. -/
def exceptionalFraction (p m : ℕ) [Fact p.Prime] (l : ℝ) : ℝ :=
  ((good p m l)ᶜ.card:ℝ)/Fintype.card (Forms p m)

theorem mem_good {p m : ℕ} [Fact p.Prime] {J : Forms p m} {l : ℝ} :
    J ∈ good p m l ↔ meanRadical J l ≤ Real.sqrt m := by simp [good]

set_option maxHeartbeats 1200000 in
/-- All principal radicals are small outside an exceptional event. This
suffices for the Bernoulli mean at any chosen density. -/
theorem finite_bound (p m : ℕ) [Fact p.Prime] (h₂ : (2:ZMod p) ≠ 0)
    {l : ℝ} (hl : l ∈ Set.Icc 0 1) :
    exceptionalFraction p m l ≤ (8:ℝ)^m/(p:ℝ)^((m.sqrt/2)^2) := by
  classical
  obtain ⟨G,hG,size⟩ := PrincipalMinor.simultaneous_nullity (ι:=Fin m) (m.sqrt/2) h₂
  have natroot : (m.sqrt:ℝ) ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.le_sqrt'.mp (le_refl m.sqrt)
  have size' : 2*(m.sqrt/2) ≤ m.sqrt := by omega
  have good_of (J : Forms p m) (hJ : J ∈ G) : J ∈ good p m l := by
    apply mem_good.mpr
    unfold meanRadical
    rw [←TrialBounds.mean_const (N := m) l (Real.sqrt m)]
    apply NonadditiveMeanCore.mean_mono hl
    intro b
    have h := (CommonForm.ambient_nullity_le J (Collision.trueSites b)).trans
      ((size J hJ (Collision.trueSites b)).le.trans size')
    exact (Nat.cast_le.mpr h : (_ : ℝ) ≤ _).trans natroot
  have sub : (good p m l)ᶜ ⊆ Gᶜ := fun _ h => Finset.mem_compl.mpr (fun a => (Finset.mem_compl.mp h) (good_of _ a))
  have frac := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card sub) : (((good p m l)ᶜ.card:ℝ)) ≤ _)
    (Nat.cast_nonneg (Fintype.card (Forms p m)) : (0:ℝ) ≤ _)
  apply frac.trans
  simp only [Fintype.card_fin,ZMod.card] at hG
  simpa only [card_compl,pow_two] using hG

private theorem dimension_le {m : ℕ} (hm : 400 ≤ m) : m ≤ 5*(m.sqrt/2)^2 := by
  let k := m.sqrt/2
  have hs : 20 ≤ m.sqrt := Nat.le_sqrt'.2 hm
  have hk : 10 ≤ k := by dsimp only [k]; omega
  have hroot : m.sqrt+1 ≤ 2*k+2 := by dsimp only [k]; omega
  have hpow := Nat.pow_le_pow_left hroot 2
  apply (Nat.lt_succ_sqrt' m).le.trans (hpow.trans ?_)
  change (2*k+2)^2 ≤ 5*k^2
  nlinarith only [Nat.mul_le_mul_right k hk,hk]

/-- A geometric upper bound using the same constants at every dimension. -/
theorem geometric_bound (p m : ℕ) [Fact p.Prime] (h₂ : (2:ZMod p) ≠ 0)
    (hm : 400 ≤ m) {l : ℝ} (hl : l ∈ Set.Icc 0 1) :
    exceptionalFraction p m l ≤ (32768/(p:ℝ))^((m.sqrt/2)^2) := by
  let k := m.sqrt/2
  have hpow : (8:ℝ)^m ≤ (8:ℝ)^(5*k^2) := pow_le_pow_right₀ (by norm_num) (dimension_le hm)
  apply (finite_bound p m h₂ hl).trans
  calc
    _ ≤ (8:ℝ)^(5*k^2)/(p:ℝ)^(k^2) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [pow_mul,div_pow]; norm_num [k]

/-- The probability tends to zero for *every* sequence of increasing one-use
dimensions. The density may be chosen independently at each dimension. -/
theorem exceptional_tendsto {p : ℕ} [Fact p.Prime] (hp : 32768 < p)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (l : ℕ → ℝ)
    (hl : ∀ i, l i ∈ Set.Icc 0 1) :
    Tendsto (fun i => exceptionalFraction p (m i) (l i)) atTop (𝓝 0) := by
  have pp : (32768:ℝ) < p := by exact_mod_cast hp
  have h₂ : (2:ZMod p) ≠ 0 := by
    intro eq
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using eq))
  have grow : Tendsto (fun x : ℕ => (x.sqrt/2)^2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro k
    refine ⟨(2*(k+1))^2, fun x hx => ?_⟩
    have r : 2*(k+1) ≤ x.sqrt := Nat.le_sqrt'.2 hx
    have rt : k ≤ x.sqrt/2 := by omega
    exact rt.trans (by simpa only [pow_two] using Nat.le_mul_self (x.sqrt/2))
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 32768/(p:ℝ))
    ((div_lt_one (by linarith : (0:ℝ) < p)).2 pp)).comp (grow.comp hm)
  apply squeeze_zero' _ _ small
  · exact Eventually.of_forall fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [hm.eventually_ge_atTop 400] with i hi
    exact geometric_bound p (m i) h₂ hi (hl i)

end Nonadditivity.NonadditiveMeanRadicalProbability
