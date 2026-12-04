import CapacityGap.NonadditiveMeanCoreTrial
import CapacityGap.QueryLaw
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Finite entropy increments for a completed mask (SM Lemma S10). -/
noncomputable section
namespace Nonadditivity.SMFiniteCompletion
open Entropy PhysicalSprinkling NonadditiveMeanCore QueryAccounting SprinkledMask MaskDerivative
open scoped Classical Matrix

/-- The retained entropy in (S14), expressed by the exact core identity
2 S(β) = |C| log p − 2 f(C). All displayed rates are in bits per site. -/
theorem retained_entropy {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l k u c ε : ℝ} (hN : 0 < N) (hl : l ∈ Set.Icc 0 1) (hk : 0 < k)
    (overhead : 0 ≤ ε) (cost : mean (added C) l ≤ N*c) :
    let f := deficit P ρ
    let δ := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2
      + ε - mean f l / (N*Real.log 2)
    TrialBounds.memory C f (Real.log p) l / Real.log 2 ≤
      l*Real.logb 2 (k^2/(p:ℝ)) + Real.logb 2 (1+((p:ℝ)-1)*u^2)
        + c*Real.logb 2 p + 2*δ := by
  intro f δ
  let L := Real.log (p:ℝ)
  let S := fun b => ((C b).card*L - 2*f (bits (C b)))/2
  have size : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have ln2 := Real.log_pos one_lt_two
  have sat : (N:ℝ)*(l*Real.log ((p:ℝ)/k) - Real.log (1+((p:ℝ)-1)*u^2)/2
      - δ*Real.log 2) ≤ mean f l := by
    dsimp only [δ, Real.logb]
    field_simp
    nlinarith only [mul_nonneg size.le (mul_nonneg overhead ln2.le)]
  have budget := core_bound_mean l (Real.log ((p:ℝ)/k)) L
    (Real.log (1+((p:ℝ)-1)*u^2)) (δ*Real.log 2) hl (Real.log_natCast_nonneg p)
    C (N*c) inc cost S f (fun b => by
      have mono := (MaskLipschitz.nested P.U P.W P.card P.orth P.conj ρ _ _ (inc b)).1
      change 0 ≤ (state P ρ (bits (sites b))).vonNeumann - (state P ρ (bits (C b))).vonNeumann at mono
      rw [bits_sites] at mono
      dsimp only [S, f, deficit]
      linarith only [mono]) sat
  simp_rw [show ∀ b, 2*S b = (C b).card*L-2*f (bits (C b)) by intro b; dsimp [S]; ring] at budget
  have scaled := div_le_div_of_nonneg_right budget size.le
  have logRatio : L-2*Real.log ((p:ℝ)/k) = Real.log (k^2/(p:ℝ)) := by
    rw [Real.log_div hp.ne' hk.ne', Real.log_div (pow_pos hk 2).ne' hp.ne', Real.log_pow]
    dsimp only [L]
    ring
  rw [logRatio] at scaled
  apply (div_le_iff₀ ln2).mpr
  change _ / (N:ℝ) ≤ _
  convert scaled using 1
  dsimp only [L, Real.logb]
  field_simp
  ring

/-- The finite gain and query divergence bounds for the actual output of a fixed input on N coordinates.
The parameter c bounds the expected added fraction (1/√m in the SM).
The query average divides by the mean number of eligible sites. -/
theorem enlarged_mask {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l t c : ℝ} (hN : 0 < N) (hl : 0 < l) (hl' : l < 1)
    (ht : 0 < t) (ht' : 2*t ≤ 1) (cost : mean (added C) l ≤ N*c)
    (hasQuery : 0 < average C l t (fun _ _ _ => 1)) :
    let h := fun s => mean (deficit P ρ) s / (N * Real.log 2)
    let A := sprinkled (deficit P ρ) (fun b => bits (C b)) l
    let mask := fun b u => joinMask (bits (C b)) u
    let D := fun b u i => Affinity.relativeEntropy
      (state P ρ (Function.update (mask b u) i true)) (state P ρ (mask b u))
    let meanD := average C l t D / average C l t (fun _ _ _ => 1) / Real.log 2
    let θ := (1-l)*t
    θ * deriv h l - c*Real.logb 2 p ≤ (A t-A 0)/(N*Real.log 2) ∧
      (θ-t*c)*meanD ≤ h (l+2*θ)-h (l+θ)+c*Real.logb 2 p := by
  intro h A mask D meanD θ
  let f := deficit P ρ
  let profile := mean f
  let mass := average C l t (fun _ _ _ => 1)
  have scale : 0 < (N:ℝ)*Real.log 2 := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos one_lt_two)
  have time : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,by linarith⟩
  have density : l ∈ Set.Icc (0:ℝ) 1 := ⟨hl.le,hl'.le⟩
  have hθ : 0 < θ := mul_pos (sub_pos.mpr hl') ht
  have cv := MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have upperDensity : l + θ ≤ 1 := by
    dsimp [θ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl'.le) (sub_nonneg.mpr time.2)]
  have tangent := cv.deriv_le_slope density (y := l+θ)
    ⟨by linarith,upperDensity⟩ (by linarith) (mean_hasDerivAt f l).differentiableAt
  change deriv profile l ≤ slope profile l (l+θ) at tangent
  rw [slope_def_field,add_sub_cancel_left,le_div_iff₀ hθ] at tangent
  have compare (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      0 ≤ A s-profile (l+(1-l)*s) ∧ A s-profile (l+(1-l)*s) ≤ (N*c)*Real.log p := by
    have hcs := coupling_mean P ρ C inc l s density hs
    exact ⟨hcs.1, hcs.2.trans (mul_le_mul_of_nonneg_right cost (Real.log_natCast_nonneg p))⟩
  have atZero := (compare 0 ⟨le_rfl,zero_le_one⟩).2
  have atOne : 0 ≤ A t-profile (l+θ) := (compare t time).1
  have atTwo := (compare (2*t) ⟨by linarith, ht'⟩).2
  rw [show (1-l)*(2*t)=2*θ by dsimp [θ]; ring] at atTwo
  simp only [mul_zero,add_zero] at atZero
  have normalizedSlope : deriv h l = deriv profile l / (N*Real.log 2) :=
    (((mean_hasDerivAt f l).differentiableAt.hasDerivAt).div_const _).deriv
  constructor
  · rw [normalizedSlope, Real.logb, le_div_iff₀ scale]
    field_simp
    nlinarith only [atZero,atOne,tangent]
  have completedConvex := SprinkledMask.convex f (fun b => bits (C b)) l density
    (MaskConvexity.deficit_supermodular P.U P.W P.card P.orth P.conj P.mul ρ)
  have second := completedConvex.deriv_le_slope time (y := 2*t) ⟨by linarith,ht'⟩
    (by linarith) (EnlargedContact.derivative f _ l t).differentiableAt
  change deriv A t ≤ slope A t (2*t) at second
  rw [slope_def_field,show 2*t-t=t by ring,le_div_iff₀ ht] at second
  have nonneg : 0 ≤ average C l t D := by
    suffices 0 ≤ average C l t D / (N:ℝ) by
      simpa using (le_div_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ)<N)).mp this
    rw [← QueryLaw.sum]
    apply Finset.sum_nonneg
    intro a _
    have off : mask a.1 a.2.1 a.2.2.val = false := a.2.2.property
    apply mul_nonneg (QueryLaw.weight_pos C density time a)
    have adj := (MaskLipschitz.adjacent P.U P.W P.card P.orth P.conj
      (mask a.1 a.2.1) a.2.2.val ρ).1
    simp only [← off,Function.update_eq_self] at adj
    rw [show D a.1 a.2.1 a.2.2.val = _ from eligible_identity P ρ _ _ off]
    dsimp only [deficit,state]
    linarith only [adj]
  have avgD : average C l t D = (1-t)*deriv A t := relative_entropy P ρ C l t
  have massBound := mass_lower_mean C (N*c) l t inc cost time.2
  have scaled := mul_le_mul_of_nonneg_right massBound (div_nonneg nonneg hasQuery.le)
  change (1-t)*((N:ℝ)*(1-l)-N*c)*(average C l t D/mass) ≤ mass*(average C l t D/mass) at scaled
  have cancel : mass*(average C l t D/mass) = average C l t D := by
    field_simp [show mass ≠ 0 from hasQuery.ne']
  rw [cancel,avgD] at scaled
  have timeLeft : 0 < 1-t := by linarith
  have weighted : ((N:ℝ)*(1-l)-N*c)*((1-t)*deriv A t/mass) ≤ deriv A t := by
    apply (mul_le_mul_iff_of_pos_left timeLeft).mp
    rwa [← mul_assoc]
  have bound := mul_le_mul_of_nonneg_left weighted ht.le
  have raw : (θ-t*c)*(average C l t D/mass)*N ≤
      profile (l+2*θ)-profile (l+θ)+(N*c)*Real.log p := by
    rw [avgD]
    dsimp only [θ]
    nlinarith only [bound,second,atOne,atTwo]
  change (θ-t*c)*(average C l t D/mass/Real.log 2) ≤
    profile (l+2*θ)/(N*Real.log 2)-profile (l+θ)/(N*Real.log 2)+c*Real.logb 2 p
  rw [Real.logb]
  apply (mul_le_mul_iff_of_pos_right scale).mp
  convert raw using 1 <;> field_simp

end Nonadditivity.SMFiniteCompletion
