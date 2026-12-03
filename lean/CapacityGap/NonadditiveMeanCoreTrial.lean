import CapacityGap.NonadditiveMeanCore
import CapacityGap.TrialBounds

/-! The finite-block entropy and divergence bounds charge the expected cost
of the original completed mask. Every estimate uses that same mask. -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask QueryAccounting Contact
open scoped Classical
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p

private theorem mean_sub (f g : Mask → ℝ) (l : ℝ) :
    mean (fun b => f b - g b) l = mean f l - mean g l := by
  simp only [mean, mul_sub, sum_sub_distrib]

/-- The completed mask has its original mean size plus the expected cost. -/
theorem mean_card (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b) (l : ℝ) :
    mean (fun b => ((C b).card : ℝ)) l = m*l + mean (added C) l := by
  have eq (b : Mask) : ((C b).card : ℝ) = count b + added C b := by
    rw [count_eq_card]
    change ((C b).card : ℝ) = ((sites b).card : ℝ) + (((C b).card-(sites b).card : ℕ) : ℝ)
    rw [Nat.cast_sub (card_le_card (inc b))]
    ring
  rw [show (fun b => ((C b).card : ℝ)) = (fun b => count b + added C b) from funext eq]
  simp only [mean, mul_add, sum_add_distrib]
  rw [← first l]
  rfl

private theorem point_cost (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b) (b c : Mask) :
    let e := deficit P ρ (joinMask (bits (C b)) c) - deficit P ρ (joinMask b c)
    0 ≤ e ∧ e ≤ added C b * Real.log p := by
  -- Specialize the one-mask entropy estimate to a rule supported only at b.
  let atMask (a : Mask) := if a = b then C b else sites a
  have sub (a : Mask) : sites a ⊆ atMask a := by
    by_cases h : a=b
    · subst a; simpa only [atMask, if_true] using inc b
    · simp [atMask, h]
  have bound (a : Mask) : (atMask a).card-(sites a).card ≤ (C b).card-(sites b).card := by
    by_cases h : a=b
    · subst a; simp [atMask]
    · simp [atMask, h]
  simpa only [atMask, if_true, added, Collision.trueSites, sites] using
    PhysicalSprinkling.cost P ρ atMask sub _ bound b c

/-- The discrepancy in the two sprinkled expectations is at most the
one-use alphabet cost times the expected number of completion sites. -/
theorem coupling_mean (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (inc : ∀ b, sites b ⊆ C b)
    (l s : ℝ) (hl : l ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    let f := deficit P ρ
    let gap := sprinkled f (fun b => bits (C b)) l s - mean f (l+(1-l)*s)
    0 ≤ gap ∧ gap ≤ mean (added C) l * Real.log p := by
  intro f gap
  let diff (b c : Mask) := f (joinMask (bits (C b)) c) - f (joinMask b c)
  have eq : gap = mean (fun b => mean (diff b) s) l := by
    dsimp only [gap, sprinkled, diff]
    rw [← mean_union]
    simp only [mean_sub]
    rfl
  have inner (b : Mask) : 0 ≤ mean (diff b) s ∧ mean (diff b) s ≤ Real.log p * added C b := by
    constructor
    · rw [← TrialBounds.mean_const (N := m) s 0]
      exact mean_mono hs fun c => (point_cost P ρ C inc b c).1
    · rw [← TrialBounds.mean_const (N := m) s (Real.log p * added C b)]
      exact mean_mono hs fun c => ((point_cost P ρ C inc b c).2).trans_eq (mul_comm _ _)
  rw [eq, mul_comm (mean _ _), ← TrialBounds.mean_scale]
  constructor
  · rw [← TrialBounds.mean_const (N := m) l 0]
    exact mean_mono hl fun b => (inner b).1
  · exact mean_mono hl fun b => (inner b).2

theorem core_bound_mean (l θ L D δ : ℝ) (hl : l ∈ Set.Icc 0 1) (hL : 0 ≤ L)
    (C : Mask → Finset (Fin m)) (r : ℝ) (inc : ∀ b, sites b ⊆ C b)
    (cost : mean (added C) l ≤ r) (S f : Mask → ℝ)
    (balance : ∀ b, 2*S b ≤ ((C b).card : ℝ)*L - 2*f b)
    (contact : (m : ℝ)*(l*θ-D/2-δ) ≤ mean f l) :
    mean (fun b => 2*S b) l ≤ (m : ℝ)*(l*(L-2*θ)+D+2*δ)+r*L := by
  have avg := mean_mono hl fun b => (balance b).trans_eq
    (show (C b).card*L-2*f b = L*(C b).card-2*f b by ring)
  rw [mean_sub, TrialBounds.mean_scale, TrialBounds.mean_scale, mean_card C inc l] at avg
  simp only [TrialBounds.mean_scale] at avg ⊢
  nlinarith only [avg, contact, mul_le_mul_of_nonneg_left cost hL]

theorem mass_lower_mean (C : Mask → Finset (Fin m)) (r l t : ℝ) (inc : ∀ b, sites b ⊆ C b)
    (cost : mean (added C) l ≤ r) (ht : t ≤ 1) :
    (1-t)*((m : ℝ)*(1-l)-r) ≤ average C l t (fun _ _ _ => 1) := by
  rw [thinning C l t (fun _ _ => 1)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht)
  have eq (b : Mask) : (∑ i, if i∈C b then 0 else (1:ℝ)) = (m:ℝ)-(C b).card := by
    have c := Finset.card_add_card_compl (C b)
    simp only [Fintype.card_fin] at c
    calc
      _ = ∑ i, if i∈(C b)ᶜ then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈C b <;> simp [hi]
      _ = ((C b)ᶜ.card : ℝ) := by rw [sum_boole, filter_mem_eq_inter, univ_inter]
      _ = _ := by exact sub_eq_of_eq_add (by exact_mod_cast c.symm.trans (Nat.add_comm _ _)) |>.symm
  simp_rw [eq]
  rw [mean_sub, TrialBounds.mean_const, mean_card C inc l]
  linarith

theorem centered_bound_mean (C : Mask → Finset (Fin m)) (r l t θ e L δ η : ℝ)
    (inc : ∀ b, sites b ⊆ C b) (cost : mean (added C) l ≤ r)
    (ht : 0 < t) (ht1 : t ≤ 1) (hθ : 0 ≤ θ)
    (D : Mask → Mask → Fin m → ℝ)
    (upper : t*average C l t D ≤ (1-t)*((m:ℝ)*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+r*L)) :
    t*average C l t (fun b c i => D b c i-θ) ≤
      (1-t)*((m:ℝ)*((1-l)*t*e+4*(1-l)*t^2/l+δ+η)+r*(L+θ*t)) := by
  rw [centered]
  have q := mul_le_mul_of_nonneg_left (mass_lower_mean C r l t inc cost ht1) (mul_nonneg ht.le hθ)
  nlinarith only [upper,q]

/-- The two secant estimates for the sprinkled physical deficit with a
mean-cost penalty at the original mask density. -/
theorem total_gain_mean (P : System p m d) (ρ : Entropy.DensityMatrix d) (core : Mask → Finset (Fin m)) (hcore : ∀ b, sites b ⊆ core b)
    (r k u l t z δ η : ℝ) (hr : mean (added core) l ≤ r) (hk : 0≤k) (hu : 0<u) (hu' : u<1)
    (hl : l = u*(1+k*u)/(1+k*u^2)) (hz : 0<z) (hzl : z<l) (hl1 : l<1)
    (ht : 0<t) (ht' : 2*t<1)
    (radial : (∑ w : V, u^(univ.filter (fun i => w i≠0)).card*Complex.normSq (ρ.matrix*P.W w).trace) ≤
      Real.exp ((m:ℝ)*(Real.log (1+k*u^2)/2+η)))
    (near : (m:ℝ)*(binaryKL l u+Real.log (1+k*u^2)/2-δ) ≤ mean (deficit P ρ) l) :
    let f := deficit P ρ
    let A := sprinkled f (fun b => bits (core b)) l
    let e := (δ+η)/z+z/(l*(1-l))
    (m:ℝ)*((1-l)*t)*(Real.log (1+k*u)-e)-r*Real.log p ≤ A t-A 0 ∧
      t*deriv A t ≤ (m:ℝ)*((1-l)*t*(Real.log (1+k*u)+e)+4*(1-l)*t^2/l+δ+η)+r*Real.log p := by
  let f := deficit P ρ
  let C (b : Mask) := bits (core b)
  let A := sprinkled f C l
  let B := binaryKL l u+Real.log (1+k*u^2)/2
  let θ := Real.log (1+k*u)
  let e := (δ+η)/z+z/(l*(1-l))
  have hl0 := hz.trans hzl
  have cv := MaskConvexity.deficit_convex P.U P.W P.card P.orth P.conj P.mul ρ
  have hsec := MaskConvexity.deficit_supermodular P.U P.W P.card P.orth P.conj P.mul ρ
  have cvA := SprinkledMask.convex f C l ⟨hl0.le,hl1.le⟩ hsec
  have ds := ContactIncrement.missing_divergence P.U P.W P.card P.orth P.conj P.mul ρ
    k u l z η δ hk hu hu' hl hz hzl hl1 radial near
  have form (b : Mask) : (∑ i, if b i then 0 else Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ b)) =
      ∑ i, if b i then 0 else f (Function.update b i true)-f b := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : b i <;> simp [h,eligible_identity P ρ,f]
  change (1-l)*(m:ℝ)*(θ-e) ≤ mean (fun b => ∑ i, if b i then 0 else
    Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ b)) l at ds
  simp_rw [form] at ds
  rw [eligible_slope,mul_assoc] at ds
  have slope := (mul_le_mul_iff_of_pos_left (sub_pos.mpr hl1)).mp ds
  have cp (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      0 ≤ A s-mean f (l+(1-l)*s) ∧ A s-mean f (l+(1-l)*s) ≤ r*Real.log p := by
    have bound := coupling_mean P ρ core hcore l s ⟨hl0.le,hl1.le⟩ hs
    exact ⟨bound.1, bound.2.trans (mul_le_mul_of_nonneg_right hr (Real.log_natCast_nonneg p))⟩
  apply EnlargedContact.secants (mean f) A l t B θ m δ η e (r*Real.log p)
    hl0 hl1 ht ht'.le (Nat.cast_nonneg _) cv cvA (mean_hasDerivAt f l).differentiableAt
    (EnlargedContact.derivative f C l t).differentiableAt near slope
  · exact sub_nonneg.mp (cp t ⟨ht.le,by linarith⟩).1
  · have h := (cp 0 ⟨le_rfl,zero_le_one⟩).2
    simp only [mul_zero,add_zero] at h
    linarith only [h]
  · let v := l+(1-l)*(2*t)
    have vpos : 0<v := by dsimp [v]; positivity
    have vlt : v<1 := by dsimp [v]; nlinarith only [mul_pos (sub_pos.mpr hl1) (sub_pos.mpr ht')]
    have upper := radial_upper P ρ k u v η vpos vlt hu hu' radial
    have cmp := MaskContact.fixed_tilt_tangent k u hk hu hu'
    rw [← hl] at cmp
    have c := mul_le_mul_of_nonneg_left (cmp v vpos vlt) (Nat.cast_nonneg m : (0:ℝ)≤_)
    have cc := (cp (2*t) ⟨by positivity,ht'.le⟩).2
    have vl : v-l=2*(1-l)*t := by dsimp [v]; ring
    rw [vl] at c
    change A (2*t)-mean f v ≤ _ at cc
    change mean f v ≤ _ at upper
    dsimp only [B,θ]
    nlinarith only [cc,upper,c]

open TrialBounds

/-- The finite-block entropy, memory, and centered divergence bounds for the
same core, controlled only by its expected number of added sites. -/
theorem physical_budget (P : System p m d) (ρ : Entropy.DensityMatrix d)
    (C : Mask → Finset (Fin m)) (r : ℝ) (extend : ∀ b,sites b⊆C b)
    (hN : 0<m) (k u l t θ L D δ η : ℝ) (size : mean (added C) l ≤ r) (hk : 0≤k) (hu : 0<u) (hu1 : u<1)
    (hl : l=u*(1+k*u)/(1+k*u^2)) (hlo : ShortfallBudget.width<l) (hl1 : l<1)
    (ht : 0<t) (ht1 : 2*t<1) (hθ : θ=Real.log (1+k*u)) (θpos : 0≤θ)
    (hL : L=Real.log (p:ℝ)) (hD : D=Real.log (1+k*u^2))
    (radial : (∑ w : Fin m → ZMod p,u^(univ.filter (fun i => w i≠0)).card*Complex.normSq (ρ.matrix*P.W w).trace) ≤
      Real.exp ((m:ℝ)*(η+Real.log (1+k*u^2)/2)))
    (near : (m:ℝ)*(l*θ-D/2-δ)≤mean (deficit P ρ) l) :
    let f := deficit P ρ
    let r' := r/(m:ℝ)
    let divg := fun b c i => Affinity.relativeEntropy (state P ρ (Function.update (joinMask (bits (C b)) c) i true))
      (state P ρ (joinMask (bits (C b)) c))
    ShortfallBudget.wordBound l t θ L δ η r' ≤ gain C f l t ∧
    memory C f L l ≤ ShortfallBudget.memoryBound l θ L D δ r' ∧
    average C l t (fun b c i => divg b c i-θ)/(m:ℝ) ≤ ShortfallBudget.centerBound l t θ L δ η r' := by
  intro f rr divg
  have Npos : 0<(m:ℝ) := Nat.cast_pos.mpr hN
  have zpos : 0<ShortfallBudget.width := by norm_num [ShortfallBudget.width]
  have lpos := zpos.trans hlo
  have t1 : t≤1 := by linarith
  have tilt := Contact.bellContact k u hk hu hu1
  dsimp only at tilt
  rw [←hl,←hθ,←hD] at tilt
  rw [add_comm η] at radial
  have n' : (m:ℝ)*(Contact.binaryKL l u+Real.log (1+k*u^2)/2-δ) ≤ mean f l := by
    rw [←hD,show Contact.binaryKL l u+D/2=l*θ-D/2 by linarith only [tilt]]
    exact near
  have total := total_gain_mean P ρ C extend r k u l t ShortfallBudget.width δ η size
    hk hu hu1 hl zpos hlo hl1 ht ht1 radial n'
  dsimp only at total
  rw [←hθ, ←hL] at total
  let e := ShortfallBudget.slopeError l δ η
  let A := sprinkled f (fun b => bits (C b)) l
  change (m:ℝ)*((1-l)*t)*(θ-e)-r*L ≤ A t-A 0 ∧
    t*deriv A t ≤ m*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+r*L at total
  have rN : rr*(m:ℝ)=r := div_mul_cancel₀ _ Npos.ne'
  have completionCost := congrArg (fun x : ℝ => x*L) rN
  constructor
  · unfold gain
    rw [gain_eq]
    apply (le_div_iff₀ Npos).2
    dsimp only [ShortfallBudget.wordBound]
    change _ ≤ A t-A 0
    nlinarith only [total.1, completionCost]
  constructor
  · let S (b : Mask) := ((C b).card*L-2*f (bits (C b)))/2
    have bal (b : Mask) : 2*S b≤(C b).card*L-2*f b := by
      have m := MaskLipschitz.nested P.U P.W P.card P.orth P.conj ρ (sites b) (C b) (extend b)
      change 0 ≤ (state P ρ (bits (sites b))).vonNeumann-(state P ρ (bits (C b))).vonNeumann ∧ _ at m
      rw [bits_sites] at m
      dsimp only [S,f,deficit]
      linarith only [m.1]
    have up := core_bound_mean l θ L D δ ⟨lpos.le,hl1.le⟩ (hL ▸ Real.log_natCast_nonneg p)
      C r extend size S f bal near
    have same (b : Mask) : 2*S b=(C b).card*L-2*f (bits (C b)) := by dsimp only [S]; ring
    simp_rw [same] at up
    apply (div_le_iff₀ Npos).2
    dsimp only [ShortfallBudget.memoryBound]
    nlinarith only [up, completionCost]
  · have relative := relative_entropy P ρ C l t
    change average C l t divg = (1-t)*deriv A t at relative
    have upper : t*average C l t divg ≤ (1-t)*(m*((1-l)*t*(θ+e)+4*(1-l)*t^2/l+δ+η)+r*L) := by
      rw [relative,mul_left_comm]
      exact mul_le_mul_of_nonneg_left total.2 (sub_nonneg.mpr t1)
    have c := centered_bound_mean C r l t θ e L δ η extend size ht t1 θpos divg upper
    apply (div_le_iff₀ Npos).2
    apply (le_of_mul_le_mul_left _ ht)
    refine c.trans_eq ?_
    unfold ShortfallBudget.centerBound
    change _ = t*((1-t)*((1-l)*e+4*(1-l)*t/l+(δ+η)/t+rr*(L/t+θ))*(m:ℝ))
    rw [←rN]
    field_simp [ht.ne',lpos.ne']
    ring

end Nonadditivity.NonadditiveMeanCore
